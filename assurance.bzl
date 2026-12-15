"""Shared axiom and native target policies for lean-pgx assurance targets."""

PGX_ALLOWED_AXIOMS = [
    "propext",
    "Classical.choice",
    "Quot.sound",
]

PGX_EXPECTED_NATIVE_TARGETS = [
    "@pg-lean+//Pg/Protocol:cstring_ascii",
    "@pg-lean+//Pg/Protocol:cstring_runtime_headers",
    "@tls13-lean++_repo_rules+bearssl//:aes_gcm",
    "@tls13-lean++_repo_rules+fiat_crypto//:fiat_nist",
    "@tls13-lean++_repo_rules+hacl//:hacl",
    "@tls13-lean++_repo_rules+mlkem_native//:mlkem768",
    "@tls13-lean+//HaclStar:hacl_shim",
    "@tls13-lean+//HaclStar:lean_runtime_headers",
]
