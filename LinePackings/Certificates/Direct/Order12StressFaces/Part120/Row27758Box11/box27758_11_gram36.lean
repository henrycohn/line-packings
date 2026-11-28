module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

/-! # Gram checks for row 27758 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_11_gram36_run : box27758_11_gram35_left.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram35_left :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram35_left

private def box27758_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram35_left 0 0 1 9 (92809665156422) false).map Grid.toRows)
private def box27758_11_gram36_left : Option (Grid 12) := box27758_11_gram36_leftRows.map Grid.ofRows
private theorem box27758_11_gram36_left_eq : splitChild? row27758Orientation.signs box27758_11_gram35_left 0 0 1 9 (92809665156422) false = box27758_11_gram36_left := by decide +kernel

private def box27758_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram35_left 0 0 1 9 (92809665156422) true).map Grid.toRows)
private def box27758_11_gram36_right : Option (Grid 12) := box27758_11_gram36_rightRows.map Grid.ofRows
private theorem box27758_11_gram36_right_eq : splitChild? row27758Orientation.signs box27758_11_gram35_left 0 0 1 9 (92809665156422) true = box27758_11_gram36_right := by decide +kernel

private def box27758_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram36_left.bind (run row27758Orientation.signs 16 0x4310409660949053607253414031954076947054759143915091409197819741))).map Grid.toRows)
private def box27758_11_gram37_run0 : Option (Grid 12) := box27758_11_gram37_run0Rows.map Grid.ofRows
private theorem box27758_11_gram37_run0_eq : (box27758_11_gram36_left.bind (run row27758Orientation.signs 16 0x4310409660949053607253414031954076947054759143915091409197819741)) = box27758_11_gram37_run0 := by decide +kernel

private theorem box27758_11_gram37_run : box27758_11_gram36_left.bind (run row27758Orientation.signs 16 0x4310409660949053607253414031954076947054759143915091409197819741) = box27758_11_gram37_run0 :=
  box27758_11_gram37_run0_eq

def box27758_11_gram37 : Tree 12 := .close 16 0x4310409660949053607253414031954076947054759143915091409197819741
private theorem box27758_11_gram37_checked : box27758_11_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram37_run (by decide +kernel)

private theorem box27758_11_gram38_run : box27758_11_gram36_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram36_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram36_right

private def box27758_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram36_right 0 0 4 6 (-96597973334867) false).map Grid.toRows)
private def box27758_11_gram38_left : Option (Grid 12) := box27758_11_gram38_leftRows.map Grid.ofRows
private theorem box27758_11_gram38_left_eq : splitChild? row27758Orientation.signs box27758_11_gram36_right 0 0 4 6 (-96597973334867) false = box27758_11_gram38_left := by decide +kernel

private def box27758_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram36_right 0 0 4 6 (-96597973334867) true).map Grid.toRows)
private def box27758_11_gram38_right : Option (Grid 12) := box27758_11_gram38_rightRows.map Grid.ofRows
private theorem box27758_11_gram38_right_eq : splitChild? row27758Orientation.signs box27758_11_gram36_right 0 0 4 6 (-96597973334867) true = box27758_11_gram38_right := by decide +kernel

private def box27758_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram38_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_11_gram39_run0 : Option (Grid 12) := box27758_11_gram39_run0Rows.map Grid.ofRows
private theorem box27758_11_gram39_run0_eq : (box27758_11_gram38_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_11_gram39_run0 := by decide +kernel

private theorem box27758_11_gram39_run : box27758_11_gram38_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_11_gram39_run0 :=
  box27758_11_gram39_run0_eq

private def box27758_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram39_run0 0 0 1 9 (112044906633969) false).map Grid.toRows)
private def box27758_11_gram39_left : Option (Grid 12) := box27758_11_gram39_leftRows.map Grid.ofRows
private theorem box27758_11_gram39_left_eq : splitChild? row27758Orientation.signs box27758_11_gram39_run0 0 0 1 9 (112044906633969) false = box27758_11_gram39_left := by decide +kernel

private def box27758_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram39_run0 0 0 1 9 (112044906633969) true).map Grid.toRows)
private def box27758_11_gram39_right : Option (Grid 12) := box27758_11_gram39_rightRows.map Grid.ofRows
private theorem box27758_11_gram39_right_eq : splitChild? row27758Orientation.signs box27758_11_gram39_run0 0 0 1 9 (112044906633969) true = box27758_11_gram39_right := by decide +kernel

private def box27758_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram39_left.bind (run row27758Orientation.signs 12 0x409660949053607253414031769470547591439150919741))).map Grid.toRows)
private def box27758_11_gram40_run0 : Option (Grid 12) := box27758_11_gram40_run0Rows.map Grid.ofRows
private theorem box27758_11_gram40_run0_eq : (box27758_11_gram39_left.bind (run row27758Orientation.signs 12 0x409660949053607253414031769470547591439150919741)) = box27758_11_gram40_run0 := by decide +kernel

private theorem box27758_11_gram40_run : box27758_11_gram39_left.bind (run row27758Orientation.signs 12 0x409660949053607253414031769470547591439150919741) = box27758_11_gram40_run0 :=
  box27758_11_gram40_run0_eq

def box27758_11_gram40 : Tree 12 := .close 12 0x409660949053607253414031769470547591439150919741
private theorem box27758_11_gram40_checked : box27758_11_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram40_run (by decide +kernel)

private def box27758_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram39_right.bind (run row27758Orientation.signs 17 0x70547591976476207054609490538541534140316194849381937591439150919541))).map Grid.toRows)
private def box27758_11_gram41_run0 : Option (Grid 12) := box27758_11_gram41_run0Rows.map Grid.ofRows
private theorem box27758_11_gram41_run0_eq : (box27758_11_gram39_right.bind (run row27758Orientation.signs 17 0x70547591976476207054609490538541534140316194849381937591439150919541)) = box27758_11_gram41_run0 := by decide +kernel

private theorem box27758_11_gram41_run : box27758_11_gram39_right.bind (run row27758Orientation.signs 17 0x70547591976476207054609490538541534140316194849381937591439150919541) = box27758_11_gram41_run0 :=
  box27758_11_gram41_run0_eq

private def box27758_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram41_run0 0 0 4 6 (-107760287403551) false).map Grid.toRows)
private def box27758_11_gram41_left : Option (Grid 12) := box27758_11_gram41_leftRows.map Grid.ofRows
private theorem box27758_11_gram41_left_eq : splitChild? row27758Orientation.signs box27758_11_gram41_run0 0 0 4 6 (-107760287403551) false = box27758_11_gram41_left := by decide +kernel

private def box27758_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram41_run0 0 0 4 6 (-107760287403551) true).map Grid.toRows)
private def box27758_11_gram41_right : Option (Grid 12) := box27758_11_gram41_rightRows.map Grid.ofRows
private theorem box27758_11_gram41_right_eq : splitChild? row27758Orientation.signs box27758_11_gram41_run0 0 0 4 6 (-107760287403551) true = box27758_11_gram41_right := by decide +kernel

private def box27758_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram41_left.bind (run row27758Orientation.signs 12 0x907575945074976470627641762061946094607270627641))).map Grid.toRows)
private def box27758_11_gram42_run0 : Option (Grid 12) := box27758_11_gram42_run0Rows.map Grid.ofRows
private theorem box27758_11_gram42_run0_eq : (box27758_11_gram41_left.bind (run row27758Orientation.signs 12 0x907575945074976470627641762061946094607270627641)) = box27758_11_gram42_run0 := by decide +kernel

private theorem box27758_11_gram42_run : box27758_11_gram41_left.bind (run row27758Orientation.signs 12 0x907575945074976470627641762061946094607270627641) = box27758_11_gram42_run0 :=
  box27758_11_gram42_run0_eq

def box27758_11_gram42 : Tree 12 := .close 12 0x907575945074976470627641762061946094607270627641
private theorem box27758_11_gram42_checked : box27758_11_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram42_run (by decide +kernel)

private def box27758_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram41_right.bind (run row27758Orientation.signs 25 0x85bab5a7a785a7b88791a84187417541a450a051a465a165719465749764759076209764a164a06460727062764161946094))).map Grid.toRows)
private def box27758_11_gram43_run0 : Option (Grid 12) := box27758_11_gram43_run0Rows.map Grid.ofRows
private theorem box27758_11_gram43_run0_eq : (box27758_11_gram41_right.bind (run row27758Orientation.signs 25 0x85bab5a7a785a7b88791a84187417541a450a051a465a165719465749764759076209764a164a06460727062764161946094)) = box27758_11_gram43_run0 := by decide +kernel

private theorem box27758_11_gram43_run : box27758_11_gram41_right.bind (run row27758Orientation.signs 25 0x85bab5a7a785a7b88791a84187417541a450a051a465a165719465749764759076209764a164a06460727062764161946094) = box27758_11_gram43_run0 :=
  box27758_11_gram43_run0_eq

def box27758_11_gram43 : Tree 12 := .close 25 0x85bab5a7a785a7b88791a84187417541a450a051a465a165719465749764759076209764a164a06460727062764161946094
private theorem box27758_11_gram43_checked : box27758_11_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram43_run (by decide +kernel)

def box27758_11_gram41 : Tree 12 := .split 17 0x70547591976476207054609490538541534140316194849381937591439150919541 4 6 (-107760287403551) box27758_11_gram42 box27758_11_gram43
private theorem box27758_11_gram41_checked : box27758_11_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram41_run box27758_11_gram41_left_eq box27758_11_gram41_right_eq box27758_11_gram42_checked box27758_11_gram43_checked

def box27758_11_gram39 : Tree 12 := .split 1 0x9764 1 9 (112044906633969) box27758_11_gram40 box27758_11_gram41
private theorem box27758_11_gram39_checked : box27758_11_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram39_run box27758_11_gram39_left_eq box27758_11_gram39_right_eq box27758_11_gram40_checked box27758_11_gram41_checked

private theorem box27758_11_gram44_run : box27758_11_gram38_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram38_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram38_right

private def box27758_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram38_right 0 0 1 9 (112044906633969) false).map Grid.toRows)
private def box27758_11_gram44_left : Option (Grid 12) := box27758_11_gram44_leftRows.map Grid.ofRows
private theorem box27758_11_gram44_left_eq : splitChild? row27758Orientation.signs box27758_11_gram38_right 0 0 1 9 (112044906633969) false = box27758_11_gram44_left := by decide +kernel

private def box27758_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram38_right 0 0 1 9 (112044906633969) true).map Grid.toRows)
private def box27758_11_gram44_right : Option (Grid 12) := box27758_11_gram44_rightRows.map Grid.ofRows
private theorem box27758_11_gram44_right_eq : splitChild? row27758Orientation.signs box27758_11_gram38_right 0 0 1 9 (112044906633969) true = box27758_11_gram44_right := by decide +kernel

private def box27758_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram44_left.bind (run row27758Orientation.signs 23 0x32108593905397419540719497647620709460947054905375918091978153414031819343915091974195419031))).map Grid.toRows)
private def box27758_11_gram45_run0 : Option (Grid 12) := box27758_11_gram45_run0Rows.map Grid.ofRows
private theorem box27758_11_gram45_run0_eq : (box27758_11_gram44_left.bind (run row27758Orientation.signs 23 0x32108593905397419540719497647620709460947054905375918091978153414031819343915091974195419031)) = box27758_11_gram45_run0 := by decide +kernel

private theorem box27758_11_gram45_run : box27758_11_gram44_left.bind (run row27758Orientation.signs 23 0x32108593905397419540719497647620709460947054905375918091978153414031819343915091974195419031) = box27758_11_gram45_run0 :=
  box27758_11_gram45_run0_eq

private def box27758_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram45_run0 0 0 4 6 (-85435659266183) false).map Grid.toRows)
private def box27758_11_gram45_left : Option (Grid 12) := box27758_11_gram45_leftRows.map Grid.ofRows
private theorem box27758_11_gram45_left_eq : splitChild? row27758Orientation.signs box27758_11_gram45_run0 0 0 4 6 (-85435659266183) false = box27758_11_gram45_left := by decide +kernel

private def box27758_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram45_run0 0 0 4 6 (-85435659266183) true).map Grid.toRows)
private def box27758_11_gram45_right : Option (Grid 12) := box27758_11_gram45_rightRows.map Grid.ofRows
private theorem box27758_11_gram45_right_eq : splitChild? row27758Orientation.signs box27758_11_gram45_run0 0 0 4 6 (-85435659266183) true = box27758_11_gram45_right := by decide +kernel

private def box27758_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram45_left.bind (run row27758Orientation.signs 8 0x73107194976473647062762076946094))).map Grid.toRows)
private def box27758_11_gram46_run0 : Option (Grid 12) := box27758_11_gram46_run0Rows.map Grid.ofRows
private theorem box27758_11_gram46_run0_eq : (box27758_11_gram45_left.bind (run row27758Orientation.signs 8 0x73107194976473647062762076946094)) = box27758_11_gram46_run0 := by decide +kernel

private theorem box27758_11_gram46_run : box27758_11_gram45_left.bind (run row27758Orientation.signs 8 0x73107194976473647062762076946094) = box27758_11_gram46_run0 :=
  box27758_11_gram46_run0_eq

def box27758_11_gram46 : Tree 12 := .close 8 0x73107194976473647062762076946094
private theorem box27758_11_gram46_checked : box27758_11_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram46_run (by decide +kernel)

private def box27758_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram45_right.bind (run row27758Orientation.signs 32 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a165719465749764736452737632325073645273763297413250736452733250762071947094976473645273526032507620529752a670946574976473649264a1649253a0627591526197414231426021606540762052a6719461947094609465749764))).map Grid.toRows)
private def box27758_11_gram47_run0 : Option (Grid 12) := box27758_11_gram47_run0Rows.map Grid.ofRows
private theorem box27758_11_gram47_run0_eq : (box27758_11_gram45_right.bind (run row27758Orientation.signs 32 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a165719465749764736452737632325073645273763297413250736452733250762071947094976473645273526032507620529752a670946574976473649264a1649253a0627591526197414231426021606540762052a6719461947094609465749764)) = box27758_11_gram47_run0 := by decide +kernel

private def box27758_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram47_run0.bind (run row27758Orientation.signs 32 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a16571946574976473645273763232507364527376329741325073645273325076207194))).map Grid.toRows)
private def box27758_11_gram47_run32 : Option (Grid 12) := box27758_11_gram47_run32Rows.map Grid.ofRows
private theorem box27758_11_gram47_run32_eq : (box27758_11_gram47_run0.bind (run row27758Orientation.signs 32 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a16571946574976473645273763232507364527376329741325073645273325076207194)) = box27758_11_gram47_run32 := by decide +kernel

private def box27758_11_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram47_run32.bind (run row27758Orientation.signs 32 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a051))).map Grid.toRows)
private def box27758_11_gram47_run64 : Option (Grid 12) := box27758_11_gram47_run64Rows.map Grid.ofRows
private theorem box27758_11_gram47_run64_eq : (box27758_11_gram47_run32.bind (run row27758Orientation.signs 32 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a051)) = box27758_11_gram47_run64 := by decide +kernel

private def box27758_11_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram47_run64.bind (run row27758Orientation.signs 20 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a0846574))).map Grid.toRows)
private def box27758_11_gram47_run96 : Option (Grid 12) := box27758_11_gram47_run96Rows.map Grid.ofRows
private theorem box27758_11_gram47_run96_eq : (box27758_11_gram47_run64.bind (run row27758Orientation.signs 20 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a0846574)) = box27758_11_gram47_run96 := by decide +kernel

private theorem box27758_11_gram47_run : box27758_11_gram45_right.bind (run row27758Orientation.signs 116 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a165719465749764736452737632325073645273763297413250736452733250762071947094976473645273526032507620529752a670946574976473649264a1649253a0627591526197414231426021606540762052a6719461947094609465749764) = box27758_11_gram47_run96 :=
  run_from_eq row27758Orientation.signs 32 84 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a165719465749764736452737632325073645273763297413250736452733250762071947094976473645273526032507620529752a670946574976473649264a1649253a0627591526197414231426021606540762052a6719461947094609465749764 box27758_11_gram47_run0_eq (run_from_eq row27758Orientation.signs 32 52 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a16571946574976473645273763232507364527376329741325073645273325076207194 box27758_11_gram47_run32_eq (run_from_eq row27758Orientation.signs 32 20 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a051 box27758_11_gram47_run64_eq (box27758_11_gram47_run96_eq)))

def box27758_11_gram47 : Tree 12 := .close 116 0xa89686a5657465a3a35276327391a841a950a4503250a398a896a2968695a0857194a184a08465749764a1545273a05276327391a8419741a950a4503250a296a165719465749764736452739253a05276327391a9503250a296976473645273925376327391a0519741a9503250a16571946574976473645273526376327391a0513250a165719465749764736452737632325073645273763297413250736452733250762071947094976473645273526032507620529752a670946574976473649264a1649253a0627591526197414231426021606540762052a6719461947094609465749764
private theorem box27758_11_gram47_checked : box27758_11_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram47_run (by decide +kernel)

def box27758_11_gram45 : Tree 12 := .split 23 0x32108593905397419540719497647620709460947054905375918091978153414031819343915091974195419031 4 6 (-85435659266183) box27758_11_gram46 box27758_11_gram47
private theorem box27758_11_gram45_checked : box27758_11_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram45_run box27758_11_gram45_left_eq box27758_11_gram45_right_eq box27758_11_gram46_checked box27758_11_gram47_checked

private def box27758_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram44_right.bind (run row27758Orientation.signs 7 0x7584859340314391509195419031))).map Grid.toRows)
private def box27758_11_gram48_run0 : Option (Grid 12) := box27758_11_gram48_run0Rows.map Grid.ofRows
private theorem box27758_11_gram48_run0_eq : (box27758_11_gram44_right.bind (run row27758Orientation.signs 7 0x7584859340314391509195419031)) = box27758_11_gram48_run0 := by decide +kernel

private theorem box27758_11_gram48_run : box27758_11_gram44_right.bind (run row27758Orientation.signs 7 0x7584859340314391509195419031) = box27758_11_gram48_run0 :=
  box27758_11_gram48_run0_eq

private def box27758_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram48_run0 0 0 4 6 (-85435659266183) false).map Grid.toRows)
private def box27758_11_gram48_left : Option (Grid 12) := box27758_11_gram48_leftRows.map Grid.ofRows
private theorem box27758_11_gram48_left_eq : splitChild? row27758Orientation.signs box27758_11_gram48_run0 0 0 4 6 (-85435659266183) false = box27758_11_gram48_left := by decide +kernel

private def box27758_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram48_run0 0 0 4 6 (-85435659266183) true).map Grid.toRows)
private def box27758_11_gram48_right : Option (Grid 12) := box27758_11_gram48_rightRows.map Grid.ofRows
private theorem box27758_11_gram48_right_eq : splitChild? row27758Orientation.signs box27758_11_gram48_run0 0 0 4 6 (-85435659266183) true = box27758_11_gram48_right := by decide +kernel

private def box27758_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram48_left.bind (run row27758Orientation.signs 9 0x976476207054759197647620709470546094))).map Grid.toRows)
private def box27758_11_gram49_run0 : Option (Grid 12) := box27758_11_gram49_run0Rows.map Grid.ofRows
private theorem box27758_11_gram49_run0_eq : (box27758_11_gram48_left.bind (run row27758Orientation.signs 9 0x976476207054759197647620709470546094)) = box27758_11_gram49_run0 := by decide +kernel

private theorem box27758_11_gram49_run : box27758_11_gram48_left.bind (run row27758Orientation.signs 9 0x976476207054759197647620709470546094) = box27758_11_gram49_run0 :=
  box27758_11_gram49_run0_eq

private def box27758_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram49_run0 0 0 1 9 (121662527372743) false).map Grid.toRows)
private def box27758_11_gram49_left : Option (Grid 12) := box27758_11_gram49_leftRows.map Grid.ofRows
private theorem box27758_11_gram49_left_eq : splitChild? row27758Orientation.signs box27758_11_gram49_run0 0 0 1 9 (121662527372743) false = box27758_11_gram49_left := by decide +kernel

private def box27758_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram49_run0 0 0 1 9 (121662527372743) true).map Grid.toRows)
private def box27758_11_gram49_right : Option (Grid 12) := box27758_11_gram49_rightRows.map Grid.ofRows
private theorem box27758_11_gram49_right_eq : splitChild? row27758Orientation.signs box27758_11_gram49_run0 0 0 1 9 (121662527372743) true = box27758_11_gram49_right := by decide +kernel

private def box27758_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram49_left.bind (run row27758Orientation.signs 32 0x60a5a085a0656574a0628091a061a841754065407620a16560946574a16485939053607270627641534140317620a495659461946094705484938193759143915091974195419031))).map Grid.toRows)
private def box27758_11_gram50_run0 : Option (Grid 12) := box27758_11_gram50_run0Rows.map Grid.ofRows
private theorem box27758_11_gram50_run0_eq : (box27758_11_gram49_left.bind (run row27758Orientation.signs 32 0x60a5a085a0656574a0628091a061a841754065407620a16560946574a16485939053607270627641534140317620a495659461946094705484938193759143915091974195419031)) = box27758_11_gram50_run0 := by decide +kernel

private def box27758_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram50_run0.bind (run row27758Orientation.signs 4 0x60a5a085a0656574))).map Grid.toRows)
private def box27758_11_gram50_run32 : Option (Grid 12) := box27758_11_gram50_run32Rows.map Grid.ofRows
private theorem box27758_11_gram50_run32_eq : (box27758_11_gram50_run0.bind (run row27758Orientation.signs 4 0x60a5a085a0656574)) = box27758_11_gram50_run32 := by decide +kernel

private theorem box27758_11_gram50_run : box27758_11_gram49_left.bind (run row27758Orientation.signs 36 0x60a5a085a0656574a0628091a061a841754065407620a16560946574a16485939053607270627641534140317620a495659461946094705484938193759143915091974195419031) = box27758_11_gram50_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x60a5a085a0656574a0628091a061a841754065407620a16560946574a16485939053607270627641534140317620a495659461946094705484938193759143915091974195419031 box27758_11_gram50_run0_eq (box27758_11_gram50_run32_eq)

def box27758_11_gram50 : Tree 12 := .close 36 0x60a5a085a0656574a0628091a061a841754065407620a16560946574a16485939053607270627641534140317620a495659461946094705484938193759143915091974195419031
private theorem box27758_11_gram50_checked : box27758_11_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram50_run (by decide +kernel)

private def box27758_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram49_right.bind (run row27758Orientation.signs 32 0x85baa861a821a16565748271a2618261874121607620a16570946094b5849764a1647054859365437591827153414031762086946594619460948493819343915091974195419031))).map Grid.toRows)
private def box27758_11_gram51_run0 : Option (Grid 12) := box27758_11_gram51_run0Rows.map Grid.ofRows
private theorem box27758_11_gram51_run0_eq : (box27758_11_gram49_right.bind (run row27758Orientation.signs 32 0x85baa861a821a16565748271a2618261874121607620a16570946094b5849764a1647054859365437591827153414031762086946594619460948493819343915091974195419031)) = box27758_11_gram51_run0 := by decide +kernel

private def box27758_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram51_run0.bind (run row27758Orientation.signs 4 0x85baa861a821a165))).map Grid.toRows)
private def box27758_11_gram51_run32 : Option (Grid 12) := box27758_11_gram51_run32Rows.map Grid.ofRows
private theorem box27758_11_gram51_run32_eq : (box27758_11_gram51_run0.bind (run row27758Orientation.signs 4 0x85baa861a821a165)) = box27758_11_gram51_run32 := by decide +kernel

private theorem box27758_11_gram51_run : box27758_11_gram49_right.bind (run row27758Orientation.signs 36 0x85baa861a821a16565748271a2618261874121607620a16570946094b5849764a1647054859365437591827153414031762086946594619460948493819343915091974195419031) = box27758_11_gram51_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x85baa861a821a16565748271a2618261874121607620a16570946094b5849764a1647054859365437591827153414031762086946594619460948493819343915091974195419031 box27758_11_gram51_run0_eq (box27758_11_gram51_run32_eq)

def box27758_11_gram51 : Tree 12 := .close 36 0x85baa861a821a16565748271a2618261874121607620a16570946094b5849764a1647054859365437591827153414031762086946594619460948493819343915091974195419031
private theorem box27758_11_gram51_checked : box27758_11_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram51_run (by decide +kernel)

def box27758_11_gram49 : Tree 12 := .split 9 0x976476207054759197647620709470546094 1 9 (121662527372743) box27758_11_gram50 box27758_11_gram51
private theorem box27758_11_gram49_checked : box27758_11_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram49_run box27758_11_gram49_left_eq box27758_11_gram49_right_eq box27758_11_gram50_checked box27758_11_gram51_checked

private def box27758_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram48_right.bind (run row27758Orientation.signs 10 0x9764762070547591976476207054709460949764))).map Grid.toRows)
private def box27758_11_gram52_run0 : Option (Grid 12) := box27758_11_gram52_run0Rows.map Grid.ofRows
private theorem box27758_11_gram52_run0_eq : (box27758_11_gram48_right.bind (run row27758Orientation.signs 10 0x9764762070547591976476207054709460949764)) = box27758_11_gram52_run0 := by decide +kernel

private theorem box27758_11_gram52_run : box27758_11_gram48_right.bind (run row27758Orientation.signs 10 0x9764762070547591976476207054709460949764) = box27758_11_gram52_run0 :=
  box27758_11_gram52_run0_eq

private def box27758_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram52_run0 0 0 1 9 (121662527372743) false).map Grid.toRows)
private def box27758_11_gram52_left : Option (Grid 12) := box27758_11_gram52_leftRows.map Grid.ofRows
private theorem box27758_11_gram52_left_eq : splitChild? row27758Orientation.signs box27758_11_gram52_run0 0 0 1 9 (121662527372743) false = box27758_11_gram52_left := by decide +kernel

private def box27758_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram52_run0 0 0 1 9 (121662527372743) true).map Grid.toRows)
private def box27758_11_gram52_right : Option (Grid 12) := box27758_11_gram52_rightRows.map Grid.ofRows
private theorem box27758_11_gram52_right_eq : splitChild? row27758Orientation.signs box27758_11_gram52_run0 0 0 1 9 (121662527372743) true = box27758_11_gram52_right := by decide +kernel

private def box27758_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram52_left.bind (run row27758Orientation.signs 32 0x409660a5a085a0656574a861a061a841a450654076208695a165709465749764a0617620709460949764a164a154705485939053a0628091534140317620a49565946194609470548193759143915091974195419031))).map Grid.toRows)
private def box27758_11_gram53_run0 : Option (Grid 12) := box27758_11_gram53_run0Rows.map Grid.ofRows
private theorem box27758_11_gram53_run0_eq : (box27758_11_gram52_left.bind (run row27758Orientation.signs 32 0x409660a5a085a0656574a861a061a841a450654076208695a165709465749764a0617620709460949764a164a154705485939053a0628091534140317620a49565946194609470548193759143915091974195419031)) = box27758_11_gram53_run0 := by decide +kernel

private def box27758_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram53_run0.bind (run row27758Orientation.signs 11 0x409660a5a085a0656574a861a061a841a45065407620))).map Grid.toRows)
private def box27758_11_gram53_run32 : Option (Grid 12) := box27758_11_gram53_run32Rows.map Grid.ofRows
private theorem box27758_11_gram53_run32_eq : (box27758_11_gram53_run0.bind (run row27758Orientation.signs 11 0x409660a5a085a0656574a861a061a841a45065407620)) = box27758_11_gram53_run32 := by decide +kernel

private theorem box27758_11_gram53_run : box27758_11_gram52_left.bind (run row27758Orientation.signs 43 0x409660a5a085a0656574a861a061a841a450654076208695a165709465749764a0617620709460949764a164a154705485939053a0628091534140317620a49565946194609470548193759143915091974195419031) = box27758_11_gram53_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x409660a5a085a0656574a861a061a841a450654076208695a165709465749764a0617620709460949764a164a154705485939053a0628091534140317620a49565946194609470548193759143915091974195419031 box27758_11_gram53_run0_eq (box27758_11_gram53_run32_eq)

def box27758_11_gram53 : Tree 12 := .close 43 0x409660a5a085a0656574a861a061a841a450654076208695a165709465749764a0617620709460949764a164a154705485939053a0628091534140317620a49565946194609470548193759143915091974195419031
private theorem box27758_11_gram53_checked : box27758_11_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram53_run (by decide +kernel)

private def box27758_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram52_right.bind (run row27758Orientation.signs 24 0x85baa861a841a450a495a165a062a0616540a1656094b584859365415341403186946594619484938193439150919541))).map Grid.toRows)
private def box27758_11_gram54_run0 : Option (Grid 12) := box27758_11_gram54_run0Rows.map Grid.ofRows
private theorem box27758_11_gram54_run0_eq : (box27758_11_gram52_right.bind (run row27758Orientation.signs 24 0x85baa861a841a450a495a165a062a0616540a1656094b584859365415341403186946594619484938193439150919541)) = box27758_11_gram54_run0 := by decide +kernel

private theorem box27758_11_gram54_run : box27758_11_gram52_right.bind (run row27758Orientation.signs 24 0x85baa861a841a450a495a165a062a0616540a1656094b584859365415341403186946594619484938193439150919541) = box27758_11_gram54_run0 :=
  box27758_11_gram54_run0_eq

def box27758_11_gram54 : Tree 12 := .close 24 0x85baa861a841a450a495a165a062a0616540a1656094b584859365415341403186946594619484938193439150919541
private theorem box27758_11_gram54_checked : box27758_11_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram54_run (by decide +kernel)

def box27758_11_gram52 : Tree 12 := .split 10 0x9764762070547591976476207054709460949764 1 9 (121662527372743) box27758_11_gram53 box27758_11_gram54
private theorem box27758_11_gram52_checked : box27758_11_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram52_run box27758_11_gram52_left_eq box27758_11_gram52_right_eq box27758_11_gram53_checked box27758_11_gram54_checked

def box27758_11_gram48 : Tree 12 := .split 7 0x7584859340314391509195419031 4 6 (-85435659266183) box27758_11_gram49 box27758_11_gram52
private theorem box27758_11_gram48_checked : box27758_11_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram48_run box27758_11_gram48_left_eq box27758_11_gram48_right_eq box27758_11_gram49_checked box27758_11_gram52_checked

def box27758_11_gram44 : Tree 12 := .split 0 0x0 1 9 (112044906633969) box27758_11_gram45 box27758_11_gram48
private theorem box27758_11_gram44_checked : box27758_11_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram44_run box27758_11_gram44_left_eq box27758_11_gram44_right_eq box27758_11_gram45_checked box27758_11_gram48_checked

def box27758_11_gram38 : Tree 12 := .split 0 0x0 4 6 (-96597973334867) box27758_11_gram39 box27758_11_gram44
private theorem box27758_11_gram38_checked : box27758_11_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram38_run box27758_11_gram38_left_eq box27758_11_gram38_right_eq box27758_11_gram39_checked box27758_11_gram44_checked

def box27758_11_gram36 : Tree 12 := .split 0 0x0 1 9 (92809665156422) box27758_11_gram37 box27758_11_gram38
theorem box27758_11_gram36_checked : box27758_11_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram36_run box27758_11_gram36_left_eq box27758_11_gram36_right_eq box27758_11_gram37_checked box27758_11_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
