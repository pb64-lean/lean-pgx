SELECT organization_id, count(*) AS total
FROM app.users
GROUP BY ROLLUP (organization_id)
ORDER BY organization_id NULLS LAST;
