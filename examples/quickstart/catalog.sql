SELECT table_schema, table_name, current_schema()::text, NULL::text
FROM information_schema.tables
WHERE table_schema = 'app' ORDER BY table_name;
