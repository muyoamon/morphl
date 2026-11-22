" morphl source files. Vim and Neovim both take `*.mpl` for Maple, so this overrides
" rather than using `setfiletype`, which keeps a filetype already set.
autocmd BufNewFile,BufRead *.mpl set filetype=morphl
