-- The configured schemas exclude this table and its CHECK.
CREATE TABLE public.other (x integer CHECK (x > 0));

CREATE TABLE app.bounds (
  lo integer NOT NULL,
  hi integer NOT NULL,
  CHECK (lo < hi)
);
INSERT INTO app.bounds VALUES (1, 2), (3, 4);

CREATE DOMAIN app.nn AS integer NOT NULL;
CREATE TYPE app.nn_card AS (id app.nn, items app.nn[]);
CREATE VIEW app.empty_scalar AS
SELECT (SELECT 1::app.nn WHERE false) AS missing;
