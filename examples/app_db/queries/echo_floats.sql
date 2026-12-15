SELECT $1::float4 AS narrow, $2::float8 AS wide, ($3::float8[])[1] AS nested,
       ARRAY[$1::float4] || $4::float4[] AS singles;
