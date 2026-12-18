\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{mathjournal}[2026/10/26 Unbranded mathematics article layout]
\DeclareOption*{\PassOptionsToClass{\CurrentOption}{amsart}}
\ProcessOptions\relax
\LoadClass[10pt,twoside,reqno]{amsart}

\RequirePackage[
  paperwidth=220mm,paperheight=293.5mm,
  inner=42.5mm,outer=42.5mm,top=42.62mm,textheight=192mm,
  headheight=12pt,headsep=14pt,footskip=25pt
]{geometry}
\RequirePackage{fancyhdr}
% Preserve the extended accents supplied by the previous manuscript class.
\RequirePackage{yhmath}

\renewcommand{\normalsize}{%
  \@setfontsize\normalsize{10}{14.7}%
  \abovedisplayskip 10pt plus 2pt minus 4pt
  \belowdisplayskip \abovedisplayskip
  \abovedisplayshortskip 0pt plus 3pt
  \belowdisplayshortskip 6pt plus 3pt minus 3pt
  \let\@listi\@listI
}
\normalsize
\linespacing=14.7pt
\normalparindent=20pt
\parindent=20pt
\parskip=0pt

\pagestyle{fancy}
\fancyhf{}
\fancyhead[LE,RO]{\normalfont\small\thepage}
\fancyhead[CE]{\normalfont\small\scshape\expandafter\MakeLowercase\expandafter{\shortauthors}}
\fancyhead[CO]{\normalfont\small\scshape\expandafter\MakeLowercase\expandafter{\shorttitle}}
\renewcommand{\headrulewidth}{0pt}
\renewcommand{\footrulewidth}{0pt}
\fancypagestyle{firstpage}{\fancyhf{}}

% The first page contains manuscript information only.
\let\@setcopyright\@empty
\let\@serieslogo\@empty
\let\@maketitle@hook\@empty
\renewcommand{\@settitle}{%
  \begin{center}
    \normalfont\fontsize{17.28}{22}\selectfont
    \@title\par
  \end{center}
}
\newcommand{\titleauthor}[2]{%
  \begin{minipage}[t]{.48\textwidth}
    \centering
    {\normalfont\normalsize\scshape #1\par}
    \vspace{4pt}
    {\normalfont\fontsize{7}{9}\selectfont #2\par}
  \end{minipage}%
}
\newcommand{\manuscriptauthors}{}
\renewcommand{\@setauthors}{%
  \par\vspace{8pt}
  \begin{center}
    {\normalfont\normalsize by\par}
    \vspace{12pt}
    \manuscriptauthors
  \end{center}
  \par\vspace{8pt}
}
\renewcommand{\@secnumfont}{\bfseries}
\renewcommand{\section}{\@startsection{section}{1}%
  \z@{20pt plus 4pt minus 3pt}{10pt plus 2pt minus 2pt}%
  {\normalfont\normalsize\bfseries\centering}}
\renewcommand{\subsection}{\@startsection{subsection}{2}%
  \z@{16pt plus 3pt minus 2pt}{7pt plus 2pt minus 1pt}%
  {\normalfont\normalsize\bfseries\raggedright}}

\newtheoremstyle{journalplain}
  {7pt plus 2pt minus 2pt}{7pt plus 2pt minus 2pt}
  {\itshape}{20pt}{\scshape}{.}{.5em}{}
\newtheoremstyle{journaldefinition}
  {7pt plus 2pt minus 2pt}{7pt plus 2pt minus 2pt}
  {\normalfont}{20pt}{\scshape}{.}{.5em}{}
\newtheoremstyle{journalremark}
  {7pt plus 2pt minus 2pt}{7pt plus 2pt minus 2pt}
  {\normalfont}{20pt}{\itshape}{.}{.5em}{}
\let\th@plain\th@journalplain
\let\th@definition\th@journaldefinition
\let\th@remark\th@journalremark

\renewenvironment{thebibliography}[1]{%
  \@bibtitlestyle
  \normalfont\bibliofont\labelsep .5em\relax
  \renewcommand\theenumiv{\arabic{enumiv}}\let\p@enumiv\@empty
  \list{\@biblabel{\theenumiv}}{%
    \settowidth\labelwidth{\@biblabel{#1}}%
    \leftmargin\labelwidth\advance\leftmargin\labelsep
    \advance\leftmargin14pt\itemindent=-14pt
    \itemsep=0pt\parsep=0pt
    \usecounter{enumiv}}%
  \sloppy\clubpenalty\@M\widowpenalty\clubpenalty
  \sfcode`\.=\@m
}{%
  \def\@noitemerr{\@latex@warning{Empty `thebibliography' environment}}%
  \endlist
}

\endinput
