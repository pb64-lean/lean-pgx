SELECT id, small_value AS small_alias, medium_value AS medium_alias,
       enabled AS enabled_alias, text_value AS text_alias
FROM app.constraint_proof_cases
ORDER BY id
