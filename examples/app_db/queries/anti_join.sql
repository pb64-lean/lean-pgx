SELECT profile.user_id
FROM app.users AS u
LEFT JOIN app.user_profiles AS profile ON u.id = profile.user_id
WHERE profile.user_id IS NULL;
