" morphl: STYLE.md's layout — two-space indentation, no tabs, 100 columns.
if exists('b:did_ftplugin')
  finish
endif
let b:did_ftplugin = 1

setlocal commentstring=//\ %s
setlocal comments=s1:/*,mb:*,ex:*/,://
setlocal expandtab shiftwidth=2 softtabstop=2 tabstop=8
setlocal textwidth=100
" A projection's `.` is not part of a name, and a keyword's `$` is.
setlocal iskeyword=@,48-57,_,$

let b:undo_ftplugin = 'setlocal commentstring< comments< expandtab< shiftwidth< '
      \ . 'softtabstop< tabstop< textwidth< iskeyword<'
