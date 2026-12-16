WITH q AS MATERIALIZED (SELECT lo, hi FROM app.bounds)
SELECT a.lo, b.hi
FROM q AS a CROSS JOIN q AS b
WHERE a.lo = 3 AND b.hi = 2;
