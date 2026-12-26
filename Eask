;; -*- mode: eask; lexical-binding: t -*-

;; Development setup for the `elph' package.
;;
;;   eask test ert test/*-test.el    run the tests
;;   eask run script test            the same
;;   eask install-deps --dev         install development dependencies
;;   eask compile                    byte-compile the package

(package "elph"
         "0.9.0"
         "Major mode for Lean")

(website-url "https://codeberg.org/mekeor/nael")
(keywords "languages")

(package-file "elph/elph.el")

(files "elph/*.el")

(script "test" "eask test ert test/*-test.el")

(source "gnu")
(source "nongnu")

(depends-on "emacs" "31.1")

;; Optional integrations, needed only to byte-compile and test them.
(development
 (depends-on "cape")
 (depends-on "consult")
 (depends-on "markdown-mode")
 ;; For `elph-sandbox'.  Not in an archive yet: built from its GitHub
 ;; repository.
 (depends-on "quicksand" :repo "travitch/quicksand.el" :fetcher 'github))
