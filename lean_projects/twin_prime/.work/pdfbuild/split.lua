local ESC = { ['\\']='\\textbackslash{}', ['{']='\\{', ['}']='\\}', ['$']='\\$',
  ['&']='\\&', ['#']='\\#', ['_']='\\_', ['%']='\\%', ['^']='\\textasciicircum{}',
  ['~']='\\textasciitilde{}' }
function Code(inl)
  local s = inl.text
  local n = utf8.len(s)
  if n == nil or #s <= 35 then return nil end
  local toks = {}
  for _, cp in utf8.codes(s) do
    local ch = utf8.char(cp)
    if ch == ' ' then toks[#toks+1] = '\\ '
    elseif ESC[ch] then toks[#toks+1] = ESC[ch]
    else toks[#toks+1] = ch end
  end
  local out, run = {}, 0
  for _, t in ipairs(toks) do
    out[#out+1] = t
    run = run + 1
    if run >= 12 and t ~= '\\ ' then out[#out+1] = '\\allowbreak '; run = 0 end
  end
  return pandoc.RawInline('tex', '\\texttt{' .. table.concat(out, '') .. '}')
end
