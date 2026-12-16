CREATE DOMAIN app.bounded_smallint AS smallint
  CHECK (VALUE >= -7 AND VALUE < 10 AND 20 > VALUE);

CREATE TABLE app.constraint_proof_cases (
  id bigint PRIMARY KEY,
  small_value app.bounded_smallint NOT NULL,
  medium_value integer,
  enabled boolean,
  text_value text NOT NULL,
  CONSTRAINT medium_bounds CHECK (
    medium_value > -100 AND medium_value <= 100 AND medium_value < 200),
  CONSTRAINT enabled_presence CHECK (
    enabled IS NULL OR (enabled = TRUE AND medium_value IS NOT NULL) OR NOT enabled),
  CONSTRAINT trimmed_position CHECK (
    POSITION('x' IN btrim(text_value)) >= 1 AND char_length(text_value) <= 10),
  CONSTRAINT nonzero_or_enabled CHECK (small_value <> 0 OR enabled = TRUE)
);

CREATE TABLE app.partial_cases (
  k integer NOT NULL,
  active boolean NOT NULL,
  CONSTRAINT active_only EXCLUDE USING btree (k WITH =) WHERE (active)
);
