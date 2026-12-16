SELECT a.lo, b.hi
FROM ONLY app.p a CROSS JOIN app.p b
WHERE b.id IS NULL;
