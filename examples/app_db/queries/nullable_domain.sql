SELECT missing, 1::int4 AS "prefix",
       ROW(missing, ARRAY[missing])::app.nn_card AS card
FROM app.empty_scalar;
