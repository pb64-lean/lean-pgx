module

public import Pgx.Typed.Session

public section

namespace Pgx.Typed.Session

theorem call_success {command : Command} {decode : Outcome command → Except Error α}
    {next : α → Execution.Program Command Outcome (Except Error β)}
    {trace : List (Execution.Event Command Outcome)} {result : β}
    (executed : Execution.Executes (call command decode next) trace (.ok result)) :
    ∃ raw value rest, decode raw = .ok value ∧ trace = ⟨command, raw⟩ :: rest ∧
      Execution.Executes (next value) rest (.ok result) := by
  cases executed with
  | call executed =>
    rename_i raw
    cases decoded : decode raw with
    | error error => simp only [decoded] at executed; cases executed
    | ok value =>
      simp only [decoded] at executed
      exact ⟨raw, value, _, decoded, rfl, executed⟩

theorem require_success {condition : Bool} {error : Error}
    {next : Execution.Program Command Outcome (Except Error α)}
    {trace : List (Execution.Event Command Outcome)} {result : α}
    (executed : Execution.Executes (require condition error next) trace (.ok result)) :
    condition = true ∧ Execution.Executes next trace (.ok result) := by
  unfold require at executed
  split at executed
  · exact ⟨by assumption, executed⟩
  · cases executed

theorem serverMajor_success (db : DatabaseDesc) (version : String) (major : Nat)
    (accepted : serverMajor db version = .ok major) :
    (∃ number, version.toNat? = some number ∧ major = number / 10000) ∧
      (major = 17 ∨ major = 18) ∧ major ∈ db.serverMajors := by
  simp only [serverMajor, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at accepted
  repeat first | contradiction | split at accepted
  all_goals try simp only [Except.ok.injEq] at accepted
  all_goals try subst major
  all_goals simp_all <;> omega

abbrev Raw := Except Pg.Error (Array Pg.Rows)

structure Transcript where
  version : Raw
  writePath : Raw
  writeTimezone : Raw
  writeEncoding : Raw
  writeStrings : Raw
  writeFormats : Raw
  timezone : Raw
  encoding : Raw
  strings : Raw
  environment : Raw
  path : Raw

def Transcript.events (t : Transcript) (db : DatabaseDesc) (connection : Pg.Connection) :
    List (Execution.Event Command Outcome) := [
  ⟨.currentSetting connection "server_version_num", t.version⟩,
  ⟨.setConfig connection "search_path" (searchPath db), t.writePath⟩,
  ⟨.setConfig connection "TimeZone" db.session.timezone, t.writeTimezone⟩,
  ⟨.setConfig connection "client_encoding" db.session.encoding, t.writeEncoding⟩,
  ⟨.setConfig connection "standard_conforming_strings" (stringsSetting db), t.writeStrings⟩,
  ⟨.installFormats connection, t.writeFormats⟩,
  ⟨.currentSetting connection "TimeZone", t.timezone⟩,
  ⟨.currentSetting connection "client_encoding", t.encoding⟩,
  ⟨.currentSetting connection "standard_conforming_strings", t.strings⟩,
  ⟨.readEnvironment connection, t.environment⟩,
  ⟨.effectiveSearchPath connection, t.path⟩]

structure Readback where
  version : String
  timezone : String
  encoding : String
  strings : String
  standard : Bool
  environment : Environment
  path : Array String

def Transcript.Decodes (t : Transcript) (values : Readback) : Prop :=
  setting "server_version_num" t.version = .ok values.version ∧
    installed "search_path" t.writePath = .ok () ∧
    installed "TimeZone" t.writeTimezone = .ok () ∧
    installed "client_encoding" t.writeEncoding = .ok () ∧
    installed "standard_conforming_strings" t.writeStrings = .ok () ∧
    installed "text formats" t.writeFormats = .ok () ∧
    setting "TimeZone" t.timezone = .ok values.timezone ∧
    setting "client_encoding" t.encoding = .ok values.encoding ∧
    setting "standard_conforming_strings" t.strings = .ok values.strings ∧
    parseBool values.strings = .ok values.standard ∧
    Session.environment t.environment = .ok values.environment ∧
    effectivePath t.path = .ok values.path

def Readback.Agrees (values : Readback) (db : DatabaseDesc) (major : Nat) : Prop :=
  (∃ number, values.version.toNat? = some number ∧ major = number / 10000) ∧
    (major = 17 ∨ major = 18) ∧ major ∈ db.serverMajors ∧
    db.session.encoding.toUpper = "UTF8" ∧ values.timezone = db.session.timezone ∧
    values.encoding.toUpper = db.session.encoding.toUpper ∧
    values.standard = db.session.standardConformingStrings ∧
    values.environment = expectedEnvironment ∧ values.path = db.session.searchPath

theorem success_trace {db : DatabaseDesc} {connection : Pg.Connection} {major : Nat}
    {trace : List (Execution.Event Command Outcome)}
    (executed : Execution.Executes (program db connection) trace (.ok major)) :
    ∃ (transcript : Transcript) (values : Readback), trace = transcript.events db connection ∧
      transcript.Decodes values ∧ values.Agrees db major := by
  unfold program at executed
  obtain ⟨r0, version, _, d0, e0, executed⟩ := call_success executed
  cases selected : serverMajor db version with
  | error error => simp only [selected] at executed; cases executed
  | ok selectedMajor =>
    simp only [selected, setup] at executed
    obtain ⟨contractEncoding, executed⟩ := require_success executed
    obtain ⟨r1, u1, _, d1, e1, executed⟩ := call_success executed
    cases u1
    obtain ⟨r2, u2, _, d2, e2, executed⟩ := call_success executed
    cases u2
    obtain ⟨r3, u3, _, d3, e3, executed⟩ := call_success executed
    cases u3
    obtain ⟨r4, u4, _, d4, e4, executed⟩ := call_success executed
    cases u4
    obtain ⟨writes, installedFormats, _, formatsOk, writeTrace, executed⟩ := call_success executed
    cases installedFormats
    obtain ⟨r5, timezone, _, d5, e5, executed⟩ := call_success executed
    obtain ⟨timezoneEq, executed⟩ := require_success executed
    obtain ⟨r6, encoding, _, d6, e6, executed⟩ := call_success executed
    obtain ⟨encodingEq, executed⟩ := require_success executed
    obtain ⟨r7, strings, _, d7, e7, executed⟩ := call_success executed
    cases parsed : parseBool strings with
    | error error => simp only [parsed] at executed; cases executed
    | ok standard =>
      simp only [parsed] at executed
      obtain ⟨standardEq, executed⟩ := require_success executed
      obtain ⟨readback, env, _, envOk, envTrace, executed⟩ := call_success executed
      obtain ⟨envEq, executed⟩ := require_success executed
      obtain ⟨r8, path, _, d8, e8, executed⟩ := call_success executed
      obtain ⟨pathEq, executed⟩ := require_success executed
      cases executed
      refine ⟨⟨r0, r1, r2, r3, r4, writes, r5, r6, r7, readback, r8⟩,
        ⟨version, timezone, encoding, strings, standard, env, path⟩, ?_, ?_, ?_⟩
      · simp_all only [Transcript.events, searchPath, stringsSetting]
      · exact ⟨d0, d1, d2, d3, d4, formatsOk, d5, d6, d7, parsed, envOk, d8⟩
      · have versionOk := serverMajor_success db version major selected
        exact ⟨versionOk.1, versionOk.2.1, versionOk.2.2,
          by simpa using contractEncoding, by simpa using timezoneEq,
          by simpa using encodingEq, by simpa using standardEq, by simpa using envEq,
          by simpa using pathEq⟩

theorem Receipt.session_agrees (receipt : Receipt db connection) :
    ∃ (transcript : Transcript) (values : Readback),
      Execution.Executes (program db connection) (transcript.events db connection) (.ok receipt.serverMajor) ∧
      transcript.Decodes values ∧ values.Agrees db receipt.serverMajor := by
  obtain ⟨trace, executed⟩ := receipt.accepted
  obtain ⟨transcript, values, traceEq, decoded, agrees⟩ := success_trace executed
  exact ⟨transcript, values, traceEq ▸ executed, decoded, agrees⟩

end Pgx.Typed.Session
