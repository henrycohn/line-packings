module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_12_gram35_run : box26365_12_gram23_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram23_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram23_right

private def box26365_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram23_right 0 0 2 9 (-174465102095357) false).map Grid.toRows)
private def box26365_12_gram35_left : Option (Grid 12) := box26365_12_gram35_leftRows.map Grid.ofRows
private theorem box26365_12_gram35_left_eq : splitChild? row26365Orientation.signs box26365_12_gram23_right 0 0 2 9 (-174465102095357) false = box26365_12_gram35_left := by decide +kernel

private def box26365_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram23_right 0 0 2 9 (-174465102095357) true).map Grid.toRows)
private def box26365_12_gram35_right : Option (Grid 12) := box26365_12_gram35_rightRows.map Grid.ofRows
private theorem box26365_12_gram35_right_eq : splitChild? row26365Orientation.signs box26365_12_gram23_right 0 0 2 9 (-174465102095357) true = box26365_12_gram35_right := by decide +kernel

private def box26365_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram35_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_12_gram36_run0 : Option (Grid 12) := box26365_12_gram36_run0Rows.map Grid.ofRows
private theorem box26365_12_gram36_run0_eq : (box26365_12_gram35_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_12_gram36_run0 := by decide +kernel

private theorem box26365_12_gram36_run : box26365_12_gram35_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_12_gram36_run0 :=
  box26365_12_gram36_run0_eq

private def box26365_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram36_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram36_left : Option (Grid 12) := box26365_12_gram36_leftRows.map Grid.ofRows
private theorem box26365_12_gram36_left_eq : splitChild? row26365Orientation.signs box26365_12_gram36_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram36_left := by decide +kernel

private def box26365_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram36_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram36_right : Option (Grid 12) := box26365_12_gram36_rightRows.map Grid.ofRows
private theorem box26365_12_gram36_right_eq : splitChild? row26365Orientation.signs box26365_12_gram36_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram36_right := by decide +kernel

private def box26365_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram36_left.bind (run row26365Orientation.signs 2 0x70423240))).map Grid.toRows)
private def box26365_12_gram37_run0 : Option (Grid 12) := box26365_12_gram37_run0Rows.map Grid.ofRows
private theorem box26365_12_gram37_run0_eq : (box26365_12_gram36_left.bind (run row26365Orientation.signs 2 0x70423240)) = box26365_12_gram37_run0 := by decide +kernel

private theorem box26365_12_gram37_run : box26365_12_gram36_left.bind (run row26365Orientation.signs 2 0x70423240) = box26365_12_gram37_run0 :=
  box26365_12_gram37_run0_eq

private def box26365_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram37_run0 0 0 2 9 (-180152676734238) false).map Grid.toRows)
private def box26365_12_gram37_left : Option (Grid 12) := box26365_12_gram37_leftRows.map Grid.ofRows
private theorem box26365_12_gram37_left_eq : splitChild? row26365Orientation.signs box26365_12_gram37_run0 0 0 2 9 (-180152676734238) false = box26365_12_gram37_left := by decide +kernel

private def box26365_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram37_run0 0 0 2 9 (-180152676734238) true).map Grid.toRows)
private def box26365_12_gram37_right : Option (Grid 12) := box26365_12_gram37_rightRows.map Grid.ofRows
private theorem box26365_12_gram37_right_eq : splitChild? row26365Orientation.signs box26365_12_gram37_run0 0 0 2 9 (-180152676734238) true = box26365_12_gram37_right := by decide +kernel

private def box26365_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram37_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461942194609465937092714290427042a821634091409130a276769274929072916296429042a261))).map Grid.toRows)
private def box26365_12_gram38_run0 : Option (Grid 12) := box26365_12_gram38_run0Rows.map Grid.ofRows
private theorem box26365_12_gram38_run0_eq : (box26365_12_gram37_left.bind (run row26365Orientation.signs 32 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461942194609465937092714290427042a821634091409130a276769274929072916296429042a261)) = box26365_12_gram38_run0 := by decide +kernel

private def box26365_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram38_run0.bind (run row26365Orientation.signs 25 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a1656194219487645293))).map Grid.toRows)
private def box26365_12_gram38_run32 : Option (Grid 12) := box26365_12_gram38_run32Rows.map Grid.ofRows
private theorem box26365_12_gram38_run32_eq : (box26365_12_gram38_run0.bind (run row26365Orientation.signs 25 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a1656194219487645293)) = box26365_12_gram38_run32 := by decide +kernel

private theorem box26365_12_gram38_run : box26365_12_gram37_left.bind (run row26365Orientation.signs 57 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461942194609465937092714290427042a821634091409130a276769274929072916296429042a261) = box26365_12_gram38_run32 :=
  run_from_eq row26365Orientation.signs 32 25 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461942194609465937092714290427042a821634091409130a276769274929072916296429042a261 box26365_12_gram38_run0_eq (box26365_12_gram38_run32_eq)

def box26365_12_gram38 : Tree 12 := .close 57 0x81b7b1a5a16587b2b1827142b532813265a152a18761a261324153217140214082b7b287b1a6a186a16561942194876452939162704265a18761a8218460934091407140a186a165719461942194609465937092714290427042a821634091409130a276769274929072916296429042a261
private theorem box26365_12_gram38_checked : box26365_12_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram38_run (by decide +kernel)

private def box26365_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram37_right.bind (run row26365Orientation.signs 32 0xa261b287a186a165619487b2916265a18761a821b2877196a186a165619421948761a8219140a2977194619465939072a74271427042a26163409130a1656394609487646593529376927492907291629642))).map Grid.toRows)
private def box26365_12_gram39_run0 : Option (Grid 12) := box26365_12_gram39_run0Rows.map Grid.ofRows
private theorem box26365_12_gram39_run0_eq : (box26365_12_gram37_right.bind (run row26365Orientation.signs 32 0xa261b287a186a165619487b2916265a18761a821b2877196a186a165619421948761a8219140a2977194619465939072a74271427042a26163409130a1656394609487646593529376927492907291629642)) = box26365_12_gram39_run0 := by decide +kernel

private def box26365_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram39_run0.bind (run row26365Orientation.signs 9 0xa261b287a186a165619487b2916265a18761))).map Grid.toRows)
private def box26365_12_gram39_run32 : Option (Grid 12) := box26365_12_gram39_run32Rows.map Grid.ofRows
private theorem box26365_12_gram39_run32_eq : (box26365_12_gram39_run0.bind (run row26365Orientation.signs 9 0xa261b287a186a165619487b2916265a18761)) = box26365_12_gram39_run32 := by decide +kernel

private theorem box26365_12_gram39_run : box26365_12_gram37_right.bind (run row26365Orientation.signs 41 0xa261b287a186a165619487b2916265a18761a821b2877196a186a165619421948761a8219140a2977194619465939072a74271427042a26163409130a1656394609487646593529376927492907291629642) = box26365_12_gram39_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xa261b287a186a165619487b2916265a18761a821b2877196a186a165619421948761a8219140a2977194619465939072a74271427042a26163409130a1656394609487646593529376927492907291629642 box26365_12_gram39_run0_eq (box26365_12_gram39_run32_eq)

private def box26365_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram39_run32 0 0 2 4 (-119220791505734) false).map Grid.toRows)
private def box26365_12_gram39_left : Option (Grid 12) := box26365_12_gram39_leftRows.map Grid.ofRows
private theorem box26365_12_gram39_left_eq : splitChild? row26365Orientation.signs box26365_12_gram39_run32 0 0 2 4 (-119220791505734) false = box26365_12_gram39_left := by decide +kernel

private def box26365_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram39_run32 0 0 2 4 (-119220791505734) true).map Grid.toRows)
private def box26365_12_gram39_right : Option (Grid 12) := box26365_12_gram39_rightRows.map Grid.ofRows
private theorem box26365_12_gram39_right_eq : splitChild? row26365Orientation.signs box26365_12_gram39_run32 0 0 2 4 (-119220791505734) true = box26365_12_gram39_right := by decide +kernel

private def box26365_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram39_left.bind (run row26365Orientation.signs 32 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261a951a82153213290216093406340914071406140b287a186a276619460949864529387b27692749270929162964271429042704260428261a821532132402140))).map Grid.toRows)
private def box26365_12_gram40_run0 : Option (Grid 12) := box26365_12_gram40_run0Rows.map Grid.ofRows
private theorem box26365_12_gram40_run0_eq : (box26365_12_gram39_left.bind (run row26365Orientation.signs 32 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261a951a82153213290216093406340914071406140b287a186a276619460949864529387b27692749270929162964271429042704260428261a821532132402140)) = box26365_12_gram40_run0 := by decide +kernel

private def box26365_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram40_run0.bind (run row26365Orientation.signs 31 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261))).map Grid.toRows)
private def box26365_12_gram40_run32 : Option (Grid 12) := box26365_12_gram40_run32Rows.map Grid.ofRows
private theorem box26365_12_gram40_run32_eq : (box26365_12_gram40_run0.bind (run row26365Orientation.signs 31 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261)) = box26365_12_gram40_run32 := by decide +kernel

private theorem box26365_12_gram40_run : box26365_12_gram39_left.bind (run row26365Orientation.signs 63 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261a951a82153213290216093406340914071406140b287a186a276619460949864529387b27692749270929162964271429042704260428261a821532132402140) = box26365_12_gram40_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261a951a82153213290216093406340914071406140b287a186a276619460949864529387b27692749270929162964271429042704260428261a821532132402140 box26365_12_gram40_run0_eq (box26365_12_gram40_run32_eq)

def box26365_12_gram40 : Tree 12 := .close 63 0xb172b132b281b2713241b3212140b1a9b9a882b7b387b28781a6a186b1a5a165619421947364326487b2b972916276427142b53265a1a861986187618261a951a82153213290216093406340914071406140b287a186a276619460949864529387b27692749270929162964271429042704260428261a821532132402140
private theorem box26365_12_gram40_checked : box26365_12_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram40_run (by decide +kernel)

private def box26365_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram39_right.bind (run row26365Orientation.signs 32 0xb172b132b281b2713240214082b7b387b1a681a6a186b1a5a16561747142b53265a18761a8218721532132902160934073407140b287a18661946094736487b2b69276927492916296427142904270426042))).map Grid.toRows)
private def box26365_12_gram41_run0 : Option (Grid 12) := box26365_12_gram41_run0Rows.map Grid.ofRows
private theorem box26365_12_gram41_run0_eq : (box26365_12_gram39_right.bind (run row26365Orientation.signs 32 0xb172b132b281b2713240214082b7b387b1a681a6a186b1a5a16561747142b53265a18761a8218721532132902160934073407140b287a18661946094736487b2b69276927492916296427142904270426042)) = box26365_12_gram41_run0 := by decide +kernel

private def box26365_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram41_run0.bind (run row26365Orientation.signs 9 0xb172b132b281b2713240214082b7b387b1a6))).map Grid.toRows)
private def box26365_12_gram41_run32 : Option (Grid 12) := box26365_12_gram41_run32Rows.map Grid.ofRows
private theorem box26365_12_gram41_run32_eq : (box26365_12_gram41_run0.bind (run row26365Orientation.signs 9 0xb172b132b281b2713240214082b7b387b1a6)) = box26365_12_gram41_run32 := by decide +kernel

private theorem box26365_12_gram41_run : box26365_12_gram39_right.bind (run row26365Orientation.signs 41 0xb172b132b281b2713240214082b7b387b1a681a6a186b1a5a16561747142b53265a18761a8218721532132902160934073407140b287a18661946094736487b2b69276927492916296427142904270426042) = box26365_12_gram41_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xb172b132b281b2713240214082b7b387b1a681a6a186b1a5a16561747142b53265a18761a8218721532132902160934073407140b287a18661946094736487b2b69276927492916296427142904270426042 box26365_12_gram41_run0_eq (box26365_12_gram41_run32_eq)

def box26365_12_gram41 : Tree 12 := .close 41 0xb172b132b281b2713240214082b7b387b1a681a6a186b1a5a16561747142b53265a18761a8218721532132902160934073407140b287a18661946094736487b2b69276927492916296427142904270426042
private theorem box26365_12_gram41_checked : box26365_12_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram41_run (by decide +kernel)

def box26365_12_gram39 : Tree 12 := .split 41 0xa261b287a186a165619487b2916265a18761a821b2877196a186a165619421948761a8219140a2977194619465939072a74271427042a26163409130a1656394609487646593529376927492907291629642 2 4 (-119220791505734) box26365_12_gram40 box26365_12_gram41
private theorem box26365_12_gram39_checked : box26365_12_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram39_run box26365_12_gram39_left_eq box26365_12_gram39_right_eq box26365_12_gram40_checked box26365_12_gram41_checked

def box26365_12_gram37 : Tree 12 := .split 2 0x70423240 2 9 (-180152676734238) box26365_12_gram38 box26365_12_gram39
private theorem box26365_12_gram37_checked : box26365_12_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram37_run box26365_12_gram37_left_eq box26365_12_gram37_right_eq box26365_12_gram38_checked box26365_12_gram39_checked

private def box26365_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram36_right.bind (run row26365Orientation.signs 32 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864a06465935293b4838043b072704260428761a82187218460934063409140714091307130a297a165639460947364a26465937492a74296427642714290427042))).map Grid.toRows)
private def box26365_12_gram42_run0 : Option (Grid 12) := box26365_12_gram42_run0Rows.map Grid.ofRows
private theorem box26365_12_gram42_run0_eq : (box26365_12_gram36_right.bind (run row26365Orientation.signs 32 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864a06465935293b4838043b072704260428761a82187218460934063409140714091307130a297a165639460947364a26465937492a74296427642714290427042)) = box26365_12_gram42_run0 := by decide +kernel

private def box26365_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram42_run0.bind (run row26365Orientation.signs 28 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864))).map Grid.toRows)
private def box26365_12_gram42_run32 : Option (Grid 12) := box26365_12_gram42_run32Rows.map Grid.ofRows
private theorem box26365_12_gram42_run32_eq : (box26365_12_gram42_run0.bind (run row26365Orientation.signs 28 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864)) = box26365_12_gram42_run32 := by decide +kernel

private theorem box26365_12_gram42_run : box26365_12_gram36_right.bind (run row26365Orientation.signs 60 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864a06465935293b4838043b072704260428761a82187218460934063409140714091307130a297a165639460947364a26465937492a74296427642714290427042) = box26365_12_gram42_run32 :=
  run_from_eq row26365Orientation.signs 32 28 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864a06465935293b4838043b072704260428761a82187218460934063409140714091307130a297a165639460947364a26465937492a74296427642714290427042 box26365_12_gram42_run0_eq (box26365_12_gram42_run32_eq)

def box26365_12_gram42 : Tree 12 := .close 60 0xb972b2818261b980b297b1a5b082b972614280429832b532813252a1a261826132415321b9802140b287b1a6a186a165b0a4619421749864a06465935293b4838043b072704260428761a82187218460934063409140714091307130a297a165639460947364a26465937492a74296427642714290427042
private theorem box26365_12_gram42_checked : box26365_12_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram42_run (by decide +kernel)

def box26365_12_gram36 : Tree 12 := .split 3 0x907270427492 2 4 (-115289225944372) box26365_12_gram37 box26365_12_gram42
private theorem box26365_12_gram36_checked : box26365_12_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram36_run box26365_12_gram36_left_eq box26365_12_gram36_right_eq box26365_12_gram37_checked box26365_12_gram42_checked

private def box26365_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_12_gram43_run0 : Option (Grid 12) := box26365_12_gram43_run0Rows.map Grid.ofRows
private theorem box26365_12_gram43_run0_eq : (box26365_12_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_12_gram43_run0 := by decide +kernel

private theorem box26365_12_gram43_run : box26365_12_gram35_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_12_gram43_run0 :=
  box26365_12_gram43_run0_eq

private def box26365_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram43_run0 0 0 2 4 (-115289225944372) false).map Grid.toRows)
private def box26365_12_gram43_left : Option (Grid 12) := box26365_12_gram43_leftRows.map Grid.ofRows
private theorem box26365_12_gram43_left_eq : splitChild? row26365Orientation.signs box26365_12_gram43_run0 0 0 2 4 (-115289225944372) false = box26365_12_gram43_left := by decide +kernel

private def box26365_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram43_run0 0 0 2 4 (-115289225944372) true).map Grid.toRows)
private def box26365_12_gram43_right : Option (Grid 12) := box26365_12_gram43_rightRows.map Grid.ofRows
private theorem box26365_12_gram43_right_eq : splitChild? row26365Orientation.signs box26365_12_gram43_run0 0 0 2 4 (-115289225944372) true = box26365_12_gram43_right := by decide +kernel

private def box26365_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram43_left.bind (run row26365Orientation.signs 4 0x9042704232402140))).map Grid.toRows)
private def box26365_12_gram44_run0 : Option (Grid 12) := box26365_12_gram44_run0Rows.map Grid.ofRows
private theorem box26365_12_gram44_run0_eq : (box26365_12_gram43_left.bind (run row26365Orientation.signs 4 0x9042704232402140)) = box26365_12_gram44_run0 := by decide +kernel

private theorem box26365_12_gram44_run : box26365_12_gram43_left.bind (run row26365Orientation.signs 4 0x9042704232402140) = box26365_12_gram44_run0 :=
  box26365_12_gram44_run0_eq

private def box26365_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram44_run0 0 0 2 9 (-168777527456476) false).map Grid.toRows)
private def box26365_12_gram44_left : Option (Grid 12) := box26365_12_gram44_leftRows.map Grid.ofRows
private theorem box26365_12_gram44_left_eq : splitChild? row26365Orientation.signs box26365_12_gram44_run0 0 0 2 9 (-168777527456476) false = box26365_12_gram44_left := by decide +kernel

private def box26365_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram44_run0 0 0 2 9 (-168777527456476) true).map Grid.toRows)
private def box26365_12_gram44_right : Option (Grid 12) := box26365_12_gram44_rightRows.map Grid.ofRows
private theorem box26365_12_gram44_right_eq : splitChild? row26365Orientation.signs box26365_12_gram44_run0 0 0 2 9 (-168777527456476) true = box26365_12_gram44_right := by decide +kernel

private def box26365_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram44_left.bind (run row26365Orientation.signs 28 0xb287619487b2a261a297b287a1869162a7428761a261a821a297a18671946194a7427142a82191409130a297529376927492907296429042))).map Grid.toRows)
private def box26365_12_gram45_run0 : Option (Grid 12) := box26365_12_gram45_run0Rows.map Grid.ofRows
private theorem box26365_12_gram45_run0_eq : (box26365_12_gram44_left.bind (run row26365Orientation.signs 28 0xb287619487b2a261a297b287a1869162a7428761a261a821a297a18671946194a7427142a82191409130a297529376927492907296429042)) = box26365_12_gram45_run0 := by decide +kernel

private theorem box26365_12_gram45_run : box26365_12_gram44_left.bind (run row26365Orientation.signs 28 0xb287619487b2a261a297b287a1869162a7428761a261a821a297a18671946194a7427142a82191409130a297529376927492907296429042) = box26365_12_gram45_run0 :=
  box26365_12_gram45_run0_eq

private def box26365_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram45_run0 0 0 2 4 (-119220791505734) false).map Grid.toRows)
private def box26365_12_gram45_left : Option (Grid 12) := box26365_12_gram45_leftRows.map Grid.ofRows
private theorem box26365_12_gram45_left_eq : splitChild? row26365Orientation.signs box26365_12_gram45_run0 0 0 2 4 (-119220791505734) false = box26365_12_gram45_left := by decide +kernel

private def box26365_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram45_run0 0 0 2 4 (-119220791505734) true).map Grid.toRows)
private def box26365_12_gram45_right : Option (Grid 12) := box26365_12_gram45_rightRows.map Grid.ofRows
private theorem box26365_12_gram45_right_eq : splitChild? row26365Orientation.signs box26365_12_gram45_run0 0 0 2 4 (-119220791505734) true = box26365_12_gram45_right := by decide +kernel

private def box26365_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram45_left.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a1656194529387b276427142b53265a187618261532191407140b2877196a186a1656194529387b2b692769274929162964271429042704265a1a821532132402140))).map Grid.toRows)
private def box26365_12_gram46_run0 : Option (Grid 12) := box26365_12_gram46_run0Rows.map Grid.ofRows
private theorem box26365_12_gram46_run0_eq : (box26365_12_gram45_left.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a1656194529387b276427142b53265a187618261532191407140b2877196a186a1656194529387b2b692769274929162964271429042704265a1a821532132402140)) = box26365_12_gram46_run0 := by decide +kernel

private def box26365_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram46_run0.bind (run row26365Orientation.signs 15 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a165))).map Grid.toRows)
private def box26365_12_gram46_run32 : Option (Grid 12) := box26365_12_gram46_run32Rows.map Grid.ofRows
private theorem box26365_12_gram46_run32_eq : (box26365_12_gram46_run0.bind (run row26365Orientation.signs 15 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a165)) = box26365_12_gram46_run32 := by decide +kernel

private theorem box26365_12_gram46_run : box26365_12_gram45_left.bind (run row26365Orientation.signs 47 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a1656194529387b276427142b53265a187618261532191407140b2877196a186a1656194529387b2b692769274929162964271429042704265a1a821532132402140) = box26365_12_gram46_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a1656194529387b276427142b53265a187618261532191407140b2877196a186a1656194529387b2b692769274929162964271429042704265a1a821532132402140 box26365_12_gram46_run0_eq (box26365_12_gram46_run32_eq)

def box26365_12_gram46 : Tree 12 := .close 47 0x82b7b28182b7b1a5a165b53265a18761b3215321b287b1a6a186b1a5a1656194529387b276427142b53265a187618261532191407140b2877196a186a1656194529387b2b692769274929162964271429042704265a1a821532132402140
private theorem box26365_12_gram46_checked : box26365_12_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram46_run (by decide +kernel)

private def box26365_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram45_right.bind (run row26365Orientation.signs 16 0x61a56593532121609340634061406310a186619460949162964290426042a821))).map Grid.toRows)
private def box26365_12_gram47_run0 : Option (Grid 12) := box26365_12_gram47_run0Rows.map Grid.ofRows
private theorem box26365_12_gram47_run0_eq : (box26365_12_gram45_right.bind (run row26365Orientation.signs 16 0x61a56593532121609340634061406310a186619460949162964290426042a821)) = box26365_12_gram47_run0 := by decide +kernel

private theorem box26365_12_gram47_run : box26365_12_gram45_right.bind (run row26365Orientation.signs 16 0x61a56593532121609340634061406310a186619460949162964290426042a821) = box26365_12_gram47_run0 :=
  box26365_12_gram47_run0_eq

def box26365_12_gram47 : Tree 12 := .close 16 0x61a56593532121609340634061406310a186619460949162964290426042a821
private theorem box26365_12_gram47_checked : box26365_12_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram47_run (by decide +kernel)

def box26365_12_gram45 : Tree 12 := .split 28 0xb287619487b2a261a297b287a1869162a7428761a261a821a297a18671946194a7427142a82191409130a297529376927492907296429042 2 4 (-119220791505734) box26365_12_gram46 box26365_12_gram47
private theorem box26365_12_gram45_checked : box26365_12_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram45_run box26365_12_gram45_left_eq box26365_12_gram45_right_eq box26365_12_gram46_checked box26365_12_gram47_checked

private def box26365_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram44_right.bind (run row26365Orientation.signs 30 0xb287a16587b2b28787b265a1b287a16587b2b287529365a18761a186719461947142a821532191409130a297a1656593529376927492639290729642))).map Grid.toRows)
private def box26365_12_gram48_run0 : Option (Grid 12) := box26365_12_gram48_run0Rows.map Grid.ofRows
private theorem box26365_12_gram48_run0_eq : (box26365_12_gram44_right.bind (run row26365Orientation.signs 30 0xb287a16587b2b28787b265a1b287a16587b2b287529365a18761a186719461947142a821532191409130a297a1656593529376927492639290729642)) = box26365_12_gram48_run0 := by decide +kernel

private theorem box26365_12_gram48_run : box26365_12_gram44_right.bind (run row26365Orientation.signs 30 0xb287a16587b2b28787b265a1b287a16587b2b287529365a18761a186719461947142a821532191409130a297a1656593529376927492639290729642) = box26365_12_gram48_run0 :=
  box26365_12_gram48_run0_eq

private def box26365_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram48_run0 0 0 2 4 (-119220791505734) false).map Grid.toRows)
private def box26365_12_gram48_left : Option (Grid 12) := box26365_12_gram48_leftRows.map Grid.ofRows
private theorem box26365_12_gram48_left_eq : splitChild? row26365Orientation.signs box26365_12_gram48_run0 0 0 2 4 (-119220791505734) false = box26365_12_gram48_left := by decide +kernel

private def box26365_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram48_run0 0 0 2 4 (-119220791505734) true).map Grid.toRows)
private def box26365_12_gram48_right : Option (Grid 12) := box26365_12_gram48_rightRows.map Grid.ofRows
private theorem box26365_12_gram48_right_eq : splitChild? row26365Orientation.signs box26365_12_gram48_run0 0 0 2 4 (-119220791505734) true = box26365_12_gram48_right := by decide +kernel

private def box26365_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram48_left.bind (run row26365Orientation.signs 32 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5a165617487645293764271427042b53265a1876153217140b287a186a16571946194529387b2b692769274929162964271427042843265a1a821532132402140))).map Grid.toRows)
private def box26365_12_gram49_run0 : Option (Grid 12) := box26365_12_gram49_run0Rows.map Grid.ofRows
private theorem box26365_12_gram49_run0_eq : (box26365_12_gram48_left.bind (run row26365Orientation.signs 32 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5a165617487645293764271427042b53265a1876153217140b287a186a16571946194529387b2b692769274929162964271427042843265a1a821532132402140)) = box26365_12_gram49_run0 := by decide +kernel

private def box26365_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram49_run0.bind (run row26365Orientation.signs 32 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5))).map Grid.toRows)
private def box26365_12_gram49_run32 : Option (Grid 12) := box26365_12_gram49_run32Rows.map Grid.ofRows
private theorem box26365_12_gram49_run32_eq : (box26365_12_gram49_run0.bind (run row26365Orientation.signs 32 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5)) = box26365_12_gram49_run32 := by decide +kernel

private def box26365_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram49_run32.bind (run row26365Orientation.signs 6 0x85323240321085ba21b882b7))).map Grid.toRows)
private def box26365_12_gram49_run64 : Option (Grid 12) := box26365_12_gram49_run64Rows.map Grid.ofRows
private theorem box26365_12_gram49_run64_eq : (box26365_12_gram49_run32.bind (run row26365Orientation.signs 6 0x85323240321085ba21b882b7)) = box26365_12_gram49_run64 := by decide +kernel

private theorem box26365_12_gram49_run : box26365_12_gram48_left.bind (run row26365Orientation.signs 70 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5a165617487645293764271427042b53265a1876153217140b287a186a16571946194529387b2b692769274929162964271427042843265a1a821532132402140) = box26365_12_gram49_run64 :=
  run_from_eq row26365Orientation.signs 32 38 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5a165617487645293764271427042b53265a1876153217140b287a186a16571946194529387b2b692769274929162964271427042843265a1a821532132402140 box26365_12_gram49_run0_eq (run_from_eq row26365Orientation.signs 32 6 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5 box26365_12_gram49_run32_eq (box26365_12_gram49_run64_eq))

def box26365_12_gram49 : Tree 12 := .close 70 0x85323240321085ba21b882b7b297b1a5a165b582b972b932b532853265a1b2818761b32185ba82b7b287a186b1a5a165617487b2b382b53265a18761b3215321714082b7b287b1a6a186b1a5a165617487645293764271427042b53265a1876153217140b287a186a16571946194529387b2b692769274929162964271427042843265a1a821532132402140
private theorem box26365_12_gram49_checked : box26365_12_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram49_run (by decide +kernel)

private def box26365_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram48_right.bind (run row26365Orientation.signs 10 0x61a5659353212160934063406094964290426042))).map Grid.toRows)
private def box26365_12_gram50_run0 : Option (Grid 12) := box26365_12_gram50_run0Rows.map Grid.ofRows
private theorem box26365_12_gram50_run0_eq : (box26365_12_gram48_right.bind (run row26365Orientation.signs 10 0x61a5659353212160934063406094964290426042)) = box26365_12_gram50_run0 := by decide +kernel

private theorem box26365_12_gram50_run : box26365_12_gram48_right.bind (run row26365Orientation.signs 10 0x61a5659353212160934063406094964290426042) = box26365_12_gram50_run0 :=
  box26365_12_gram50_run0_eq

def box26365_12_gram50 : Tree 12 := .close 10 0x61a5659353212160934063406094964290426042
private theorem box26365_12_gram50_checked : box26365_12_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram50_run (by decide +kernel)

def box26365_12_gram48 : Tree 12 := .split 30 0xb287a16587b2b28787b265a1b287a16587b2b287529365a18761a186719461947142a821532191409130a297a1656593529376927492639290729642 2 4 (-119220791505734) box26365_12_gram49 box26365_12_gram50
private theorem box26365_12_gram48_checked : box26365_12_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram48_run box26365_12_gram48_left_eq box26365_12_gram48_right_eq box26365_12_gram49_checked box26365_12_gram50_checked

def box26365_12_gram44 : Tree 12 := .split 4 0x9042704232402140 2 9 (-168777527456476) box26365_12_gram45 box26365_12_gram48
private theorem box26365_12_gram44_checked : box26365_12_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram44_run box26365_12_gram44_left_eq box26365_12_gram44_right_eq box26365_12_gram45_checked box26365_12_gram48_checked

private def box26365_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram43_right.bind (run row26365Orientation.signs 32 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186a1653294619421949864876465935293814360429041a821329084609340634091409130a297a16563946094a264659376927492a7429642764290427042a261))).map Grid.toRows)
private def box26365_12_gram51_run0 : Option (Grid 12) := box26365_12_gram51_run0Rows.map Grid.ofRows
private theorem box26365_12_gram51_run0_eq : (box26365_12_gram43_right.bind (run row26365Orientation.signs 32 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186a1653294619421949864876465935293814360429041a821329084609340634091409130a297a16563946094a264659376927492a7429642764290427042a261)) = box26365_12_gram51_run0 := by decide +kernel

private def box26365_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram51_run0.bind (run row26365Orientation.signs 31 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186))).map Grid.toRows)
private def box26365_12_gram51_run32 : Option (Grid 12) := box26365_12_gram51_run32Rows.map Grid.ofRows
private theorem box26365_12_gram51_run32_eq : (box26365_12_gram51_run0.bind (run row26365Orientation.signs 31 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186)) = box26365_12_gram51_run32 := by decide +kernel

private theorem box26365_12_gram51_run : box26365_12_gram43_right.bind (run row26365Orientation.signs 63 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186a1653294619421949864876465935293814360429041a821329084609340634091409130a297a16563946094a264659376927492a7429642764290427042a261) = box26365_12_gram51_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186a1653294619421949864876465935293814360429041a821329084609340634091409130a297a16563946094a264659376927492a7429642764290427042a261 box26365_12_gram51_run0_eq (box26365_12_gram51_run32_eq)

def box26365_12_gram51 : Tree 12 := .close 63 0xb072b062b681b2818261b621b1a9b0a9b297a186b1a5a165b983b38261429832b532813265a152a1a2618261a061a951a8215321934032402140b287a186a1653294619421949864876465935293814360429041a821329084609340634091409130a297a16563946094a264659376927492a7429642764290427042a261
private theorem box26365_12_gram51_checked : box26365_12_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram51_run (by decide +kernel)

def box26365_12_gram43 : Tree 12 := .split 3 0x907270427492 2 4 (-115289225944372) box26365_12_gram44 box26365_12_gram51
private theorem box26365_12_gram43_checked : box26365_12_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram43_run box26365_12_gram43_left_eq box26365_12_gram43_right_eq box26365_12_gram44_checked box26365_12_gram51_checked

def box26365_12_gram35 : Tree 12 := .split 0 0x0 2 9 (-174465102095357) box26365_12_gram36 box26365_12_gram43
theorem box26365_12_gram35_checked : box26365_12_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram35_run box26365_12_gram35_left_eq box26365_12_gram35_right_eq box26365_12_gram36_checked box26365_12_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
