INSERT INTO app.t AS old VALUES (1) RETURNING WITH (OLD AS prev) prev.id;
