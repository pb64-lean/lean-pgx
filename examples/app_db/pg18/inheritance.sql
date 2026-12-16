CREATE SCHEMA app;
CREATE TABLE app.p(id int NOT NULL NO INHERIT, lo int, hi int, CHECK (lo < hi));
CREATE TABLE app.c() INHERITS (app.p);
INSERT INTO app.p VALUES (1,3,4);
INSERT INTO app.c VALUES (NULL,1,2);
CREATE TABLE app.t(id int NOT NULL);
