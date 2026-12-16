SELECT
  $1::app.blob[] AS blobs,
  $2::text[] AS labels,
  $3::app.positive_nullable[] AS bound_items,
  ARRAY[NULL::app.positive_nullable] AS nullable_items,
  app.audit_text_range('a"b', 'z') AS quoted_range,
  app.audit_text_range('a{b', 'z') AS brace_range;
