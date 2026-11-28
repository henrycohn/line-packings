module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box07.Bounds

/-! # Gram checks for row 27758 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_7_gram39_run : box27758_7_gram23_right.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram23_right :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram23_right

private def box27758_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram23_right 0 0 1 9 (89722844770605) false).map Grid.toRows)
private def box27758_7_gram39_left : Option (Grid 12) := box27758_7_gram39_leftRows.map Grid.ofRows
private theorem box27758_7_gram39_left_eq : splitChild? row27758Orientation.signs box27758_7_gram23_right 0 0 1 9 (89722844770605) false = box27758_7_gram39_left := by decide +kernel

private def box27758_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram23_right 0 0 1 9 (89722844770605) true).map Grid.toRows)
private def box27758_7_gram39_right : Option (Grid 12) := box27758_7_gram39_rightRows.map Grid.ofRows
private theorem box27758_7_gram39_right_eq : splitChild? row27758Orientation.signs box27758_7_gram23_right 0 0 1 9 (89722844770605) true = box27758_7_gram39_right := by decide +kernel

private def box27758_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram39_left.bind (run row27758Orientation.signs 23 0xa495a950732070548593a06275918491439180915091978195408193609391539053a05153414031954043915091))).map Grid.toRows)
private def box27758_7_gram40_run0 : Option (Grid 12) := box27758_7_gram40_run0Rows.map Grid.ofRows
private theorem box27758_7_gram40_run0_eq : (box27758_7_gram39_left.bind (run row27758Orientation.signs 23 0xa495a950732070548593a06275918491439180915091978195408193609391539053a05153414031954043915091)) = box27758_7_gram40_run0 := by decide +kernel

private theorem box27758_7_gram40_run : box27758_7_gram39_left.bind (run row27758Orientation.signs 23 0xa495a950732070548593a06275918491439180915091978195408193609391539053a05153414031954043915091) = box27758_7_gram40_run0 :=
  box27758_7_gram40_run0_eq

private def box27758_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram40_run0 0 0 4 6 (-48187109742758) false).map Grid.toRows)
private def box27758_7_gram40_left : Option (Grid 12) := box27758_7_gram40_leftRows.map Grid.ofRows
private theorem box27758_7_gram40_left_eq : splitChild? row27758Orientation.signs box27758_7_gram40_run0 0 0 4 6 (-48187109742758) false = box27758_7_gram40_left := by decide +kernel

private def box27758_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram40_run0 0 0 4 6 (-48187109742758) true).map Grid.toRows)
private def box27758_7_gram40_right : Option (Grid 12) := box27758_7_gram40_rightRows.map Grid.ofRows
private theorem box27758_7_gram40_right_eq : splitChild? row27758Orientation.signs box27758_7_gram40_run0 0 0 4 6 (-48187109742758) true = box27758_7_gram40_right := by decide +kernel

private def box27758_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram40_left.bind (run row27758Orientation.signs 24 0x85baa896b590a950b9a8a896a084a064b072a950a450a051a896a154a950a450a051a154a450a062a05186946094a154))).map Grid.toRows)
private def box27758_7_gram41_run0 : Option (Grid 12) := box27758_7_gram41_run0Rows.map Grid.ofRows
private theorem box27758_7_gram41_run0_eq : (box27758_7_gram40_left.bind (run row27758Orientation.signs 24 0x85baa896b590a950b9a8a896a084a064b072a950a450a051a896a154a950a450a051a154a450a062a05186946094a154)) = box27758_7_gram41_run0 := by decide +kernel

private theorem box27758_7_gram41_run : box27758_7_gram40_left.bind (run row27758Orientation.signs 24 0x85baa896b590a950b9a8a896a084a064b072a950a450a051a896a154a950a450a051a154a450a062a05186946094a154) = box27758_7_gram41_run0 :=
  box27758_7_gram41_run0_eq

def box27758_7_gram41 : Tree 12 := .close 24 0x85baa896b590a950b9a8a896a084a064b072a950a450a051a896a154a950a450a051a154a450a062a05186946094a154
private theorem box27758_7_gram41_checked : box27758_7_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram41_run (by decide +kernel)

private def box27758_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram40_right.bind (run row27758Orientation.signs 32 0x73645273763252313250213073645273763252313250213073645273a0515231325021305210a15452732173763232502130a495736452737632a9503250521073647632a05121303250521052a6769465947364a1542130))).map Grid.toRows)
private def box27758_7_gram42_run0 : Option (Grid 12) := box27758_7_gram42_run0Rows.map Grid.ofRows
private theorem box27758_7_gram42_run0_eq : (box27758_7_gram40_right.bind (run row27758Orientation.signs 32 0x73645273763252313250213073645273763252313250213073645273a0515231325021305210a15452732173763232502130a495736452737632a9503250521073647632a05121303250521052a6769465947364a1542130)) = box27758_7_gram42_run0 := by decide +kernel

private def box27758_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram42_run0.bind (run row27758Orientation.signs 12 0x736452737632523132502130736452737632523132502130))).map Grid.toRows)
private def box27758_7_gram42_run32 : Option (Grid 12) := box27758_7_gram42_run32Rows.map Grid.ofRows
private theorem box27758_7_gram42_run32_eq : (box27758_7_gram42_run0.bind (run row27758Orientation.signs 12 0x736452737632523132502130736452737632523132502130)) = box27758_7_gram42_run32 := by decide +kernel

private theorem box27758_7_gram42_run : box27758_7_gram40_right.bind (run row27758Orientation.signs 44 0x73645273763252313250213073645273763252313250213073645273a0515231325021305210a15452732173763232502130a495736452737632a9503250521073647632a05121303250521052a6769465947364a1542130) = box27758_7_gram42_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x73645273763252313250213073645273763252313250213073645273a0515231325021305210a15452732173763232502130a495736452737632a9503250521073647632a05121303250521052a6769465947364a1542130 box27758_7_gram42_run0_eq (box27758_7_gram42_run32_eq)

private def box27758_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram42_run32 0 0 1 9 (72116593195757) false).map Grid.toRows)
private def box27758_7_gram42_left : Option (Grid 12) := box27758_7_gram42_leftRows.map Grid.ofRows
private theorem box27758_7_gram42_left_eq : splitChild? row27758Orientation.signs box27758_7_gram42_run32 0 0 1 9 (72116593195757) false = box27758_7_gram42_left := by decide +kernel

private def box27758_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram42_run32 0 0 1 9 (72116593195757) true).map Grid.toRows)
private def box27758_7_gram42_right : Option (Grid 12) := box27758_7_gram42_rightRows.map Grid.ofRows
private theorem box27758_7_gram42_right_eq : splitChild? row27758Orientation.signs box27758_7_gram42_run32 0 0 1 9 (72116593195757) true = box27758_7_gram42_right := by decide +kernel

private def box27758_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram42_left.bind (run row27758Orientation.signs 30 0x52a6a2856574859352737632827187415341325095408230213073205210829686947394819470948491439180915091409197819741925032502130))).map Grid.toRows)
private def box27758_7_gram43_run0 : Option (Grid 12) := box27758_7_gram43_run0Rows.map Grid.ofRows
private theorem box27758_7_gram43_run0_eq : (box27758_7_gram42_left.bind (run row27758Orientation.signs 30 0x52a6a2856574859352737632827187415341325095408230213073205210829686947394819470948491439180915091409197819741925032502130)) = box27758_7_gram43_run0 := by decide +kernel

private theorem box27758_7_gram43_run : box27758_7_gram42_left.bind (run row27758Orientation.signs 30 0x52a6a2856574859352737632827187415341325095408230213073205210829686947394819470948491439180915091409197819741925032502130) = box27758_7_gram43_run0 :=
  box27758_7_gram43_run0_eq

def box27758_7_gram43 : Tree 12 := .close 30 0x52a6a2856574859352737632827187415341325095408230213073205210829686947394819470948491439180915091409197819741925032502130
private theorem box27758_7_gram43_checked : box27758_7_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram43_run (by decide +kernel)

private def box27758_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram42_right.bind (run row27758Orientation.signs 32 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364705452732173925390537632759184919781854153414031a9509250325095408230213073205210736470548193527375914391809150919781974132502130))).map Grid.toRows)
private def box27758_7_gram44_run0 : Option (Grid 12) := box27758_7_gram44_run0Rows.map Grid.ofRows
private theorem box27758_7_gram44_run0_eq : (box27758_7_gram42_right.bind (run row27758Orientation.signs 32 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364705452732173925390537632759184919781854153414031a9509250325095408230213073205210736470548193527375914391809150919781974132502130)) = box27758_7_gram44_run0 := by decide +kernel

private def box27758_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram44_run0.bind (run row27758Orientation.signs 28 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364))).map Grid.toRows)
private def box27758_7_gram44_run32 : Option (Grid 12) := box27758_7_gram44_run32Rows.map Grid.ofRows
private theorem box27758_7_gram44_run32_eq : (box27758_7_gram44_run0.bind (run row27758Orientation.signs 28 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364)) = box27758_7_gram44_run32 := by decide +kernel

private theorem box27758_7_gram44_run : box27758_7_gram42_right.bind (run row27758Orientation.signs 60 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364705452732173925390537632759184919781854153414031a9509250325095408230213073205210736470548193527375914391809150919781974132502130) = box27758_7_gram44_run32 :=
  run_from_eq row27758Orientation.signs 32 28 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364705452732173925390537632759184919781854153414031a9509250325095408230213073205210736470548193527375914391809150919781974132502130 box27758_7_gram44_run0_eq (box27758_7_gram44_run32_eq)

def box27758_7_gram44 : Tree 12 := .close 60 0x85a2a852a896a296829652739253a951523192503250213052107364a1545273a182763232509540213073205210a2968296a49586947364705452732173925390537632759184919781854153414031a9509250325095408230213073205210736470548193527375914391809150919781974132502130
private theorem box27758_7_gram44_checked : box27758_7_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram44_run (by decide +kernel)

def box27758_7_gram42 : Tree 12 := .split 44 0x73645273763252313250213073645273763252313250213073645273a0515231325021305210a15452732173763232502130a495736452737632a9503250521073647632a05121303250521052a6769465947364a1542130 1 9 (72116593195757) box27758_7_gram43 box27758_7_gram44
private theorem box27758_7_gram42_checked : box27758_7_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram42_run box27758_7_gram42_left_eq box27758_7_gram42_right_eq box27758_7_gram43_checked box27758_7_gram44_checked

def box27758_7_gram40 : Tree 12 := .split 23 0xa495a950732070548593a06275918491439180915091978195408193609391539053a05153414031954043915091 4 6 (-48187109742758) box27758_7_gram41 box27758_7_gram42
private theorem box27758_7_gram40_checked : box27758_7_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram40_run box27758_7_gram40_left_eq box27758_7_gram40_right_eq box27758_7_gram41_checked box27758_7_gram42_checked

private def box27758_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram39_right.bind (run row27758Orientation.signs 3 0x619343915091))).map Grid.toRows)
private def box27758_7_gram45_run0 : Option (Grid 12) := box27758_7_gram45_run0Rows.map Grid.ofRows
private theorem box27758_7_gram45_run0_eq : (box27758_7_gram39_right.bind (run row27758Orientation.signs 3 0x619343915091)) = box27758_7_gram45_run0 := by decide +kernel

private theorem box27758_7_gram45_run : box27758_7_gram39_right.bind (run row27758Orientation.signs 3 0x619343915091) = box27758_7_gram45_run0 :=
  box27758_7_gram45_run0_eq

private def box27758_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram45_run0 0 0 4 6 (-48187109742758) false).map Grid.toRows)
private def box27758_7_gram45_left : Option (Grid 12) := box27758_7_gram45_leftRows.map Grid.ofRows
private theorem box27758_7_gram45_left_eq : splitChild? row27758Orientation.signs box27758_7_gram45_run0 0 0 4 6 (-48187109742758) false = box27758_7_gram45_left := by decide +kernel

private def box27758_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram45_run0 0 0 4 6 (-48187109742758) true).map Grid.toRows)
private def box27758_7_gram45_right : Option (Grid 12) := box27758_7_gram45_rightRows.map Grid.ofRows
private theorem box27758_7_gram45_right_eq : splitChild? row27758Orientation.signs box27758_7_gram45_run0 0 0 4 6 (-48187109742758) true = box27758_7_gram45_right := by decide +kernel

private theorem box27758_7_gram46_run : box27758_7_gram45_left.bind (run row27758Orientation.signs 0 0x0) = box27758_7_gram45_left :=
  run_from_zero row27758Orientation.signs 0 box27758_7_gram45_left

private def box27758_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram45_left 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27758_7_gram46_left : Option (Grid 12) := box27758_7_gram46_leftRows.map Grid.ofRows
private theorem box27758_7_gram46_left_eq : splitChild? row27758Orientation.signs box27758_7_gram45_left 0 0 1 9 (109226265707833) false = box27758_7_gram46_left := by decide +kernel

private def box27758_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram45_left 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27758_7_gram46_right : Option (Grid 12) := box27758_7_gram46_rightRows.map Grid.ofRows
private theorem box27758_7_gram46_right_eq : splitChild? row27758Orientation.signs box27758_7_gram45_left 0 0 1 9 (109226265707833) true = box27758_7_gram46_right := by decide +kernel

private def box27758_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram46_left.bind (run row27758Orientation.signs 29 0x32505210705485939053759180919540213052a69764327065407620709460947054905375918491978153414031819373914391509197419541))).map Grid.toRows)
private def box27758_7_gram47_run0 : Option (Grid 12) := box27758_7_gram47_run0Rows.map Grid.ofRows
private theorem box27758_7_gram47_run0_eq : (box27758_7_gram46_left.bind (run row27758Orientation.signs 29 0x32505210705485939053759180919540213052a69764327065407620709460947054905375918491978153414031819373914391509197419541)) = box27758_7_gram47_run0 := by decide +kernel

private theorem box27758_7_gram47_run : box27758_7_gram46_left.bind (run row27758Orientation.signs 29 0x32505210705485939053759180919540213052a69764327065407620709460947054905375918491978153414031819373914391509197419541) = box27758_7_gram47_run0 :=
  box27758_7_gram47_run0_eq

private def box27758_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram47_run0 0 0 4 6 (-59512556932131) false).map Grid.toRows)
private def box27758_7_gram47_left : Option (Grid 12) := box27758_7_gram47_leftRows.map Grid.ofRows
private theorem box27758_7_gram47_left_eq : splitChild? row27758Orientation.signs box27758_7_gram47_run0 0 0 4 6 (-59512556932131) false = box27758_7_gram47_left := by decide +kernel

private def box27758_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram47_run0 0 0 4 6 (-59512556932131) true).map Grid.toRows)
private def box27758_7_gram47_right : Option (Grid 12) := box27758_7_gram47_rightRows.map Grid.ofRows
private theorem box27758_7_gram47_right_eq : splitChild? row27758Orientation.signs box27758_7_gram47_run0 0 0 4 6 (-59512556932131) true = box27758_7_gram47_right := by decide +kernel

private def box27758_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram47_left.bind (run row27758Orientation.signs 32 0xa89686a5869565747632a981a841a950a450a1656574736476327591a0513250a165657497647364527352637632325052735263325052a665747364a062526165402130762061946094))).map Grid.toRows)
private def box27758_7_gram48_run0 : Option (Grid 12) := box27758_7_gram48_run0Rows.map Grid.ofRows
private theorem box27758_7_gram48_run0_eq : (box27758_7_gram47_left.bind (run row27758Orientation.signs 32 0xa89686a5869565747632a981a841a950a450a1656574736476327591a0513250a165657497647364527352637632325052735263325052a665747364a062526165402130762061946094)) = box27758_7_gram48_run0 := by decide +kernel

private def box27758_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram48_run0.bind (run row27758Orientation.signs 5 0xa89686a5869565747632))).map Grid.toRows)
private def box27758_7_gram48_run32 : Option (Grid 12) := box27758_7_gram48_run32Rows.map Grid.ofRows
private theorem box27758_7_gram48_run32_eq : (box27758_7_gram48_run0.bind (run row27758Orientation.signs 5 0xa89686a5869565747632)) = box27758_7_gram48_run32 := by decide +kernel

private theorem box27758_7_gram48_run : box27758_7_gram47_left.bind (run row27758Orientation.signs 37 0xa89686a5869565747632a981a841a950a450a1656574736476327591a0513250a165657497647364527352637632325052735263325052a665747364a062526165402130762061946094) = box27758_7_gram48_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0xa89686a5869565747632a981a841a950a450a1656574736476327591a0513250a165657497647364527352637632325052735263325052a665747364a062526165402130762061946094 box27758_7_gram48_run0_eq (box27758_7_gram48_run32_eq)

def box27758_7_gram48 : Tree 12 := .close 37 0xa89686a5869565747632a981a841a950a450a1656574736476327591a0513250a165657497647364527352637632325052735263325052a665747364a062526165402130762061946094
private theorem box27758_7_gram48_checked : box27758_7_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram48_run (by decide +kernel)

private def box27758_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram47_right.bind (run row27758Orientation.signs 32 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a1656574736452735263925376327591a9503250719497647364527352637632a061325052a6a16573645263a062325065407620521052a68694619470946094976465402130))).map Grid.toRows)
private def box27758_7_gram49_run0 : Option (Grid 12) := box27758_7_gram49_run0Rows.map Grid.ofRows
private theorem box27758_7_gram49_run0_eq : (box27758_7_gram47_right.bind (run row27758Orientation.signs 32 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a1656574736452735263925376327591a9503250719497647364527352637632a061325052a6a16573645263a062325065407620521052a68694619470946094976465402130)) = box27758_7_gram49_run0 := by decide +kernel

private def box27758_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram49_run0.bind (run row27758Orientation.signs 17 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a16565747364))).map Grid.toRows)
private def box27758_7_gram49_run32 : Option (Grid 12) := box27758_7_gram49_run32Rows.map Grid.ofRows
private theorem box27758_7_gram49_run32_eq : (box27758_7_gram49_run0.bind (run row27758Orientation.signs 17 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a16565747364)) = box27758_7_gram49_run32 := by decide +kernel

private theorem box27758_7_gram49_run : box27758_7_gram47_right.bind (run row27758Orientation.signs 49 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a1656574736452735263925376327591a9503250719497647364527352637632a061325052a6a16573645263a062325065407620521052a68694619470946094976465402130) = box27758_7_gram49_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a1656574736452735263925376327591a9503250719497647364527352637632a061325052a6a16573645263a062325065407620521052a68694619470946094976465402130 box27758_7_gram49_run0_eq (box27758_7_gram49_run32_eq)

def box27758_7_gram49 : Tree 12 := .close 49 0x86a4a864a450a098a98686a56574a0527632a82132502130a2968296a1656574736452735263925376327591a9503250719497647364527352637632a061325052a6a16573645263a062325065407620521052a68694619470946094976465402130
private theorem box27758_7_gram49_checked : box27758_7_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram49_run (by decide +kernel)

def box27758_7_gram47 : Tree 12 := .split 29 0x32505210705485939053759180919540213052a69764327065407620709460947054905375918491978153414031819373914391509197419541 4 6 (-59512556932131) box27758_7_gram48 box27758_7_gram49
private theorem box27758_7_gram47_checked : box27758_7_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram47_run box27758_7_gram47_left_eq box27758_7_gram47_right_eq box27758_7_gram48_checked box27758_7_gram49_checked

private def box27758_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram46_right.bind (run row27758Orientation.signs 13 0xa0626053609465939053534150414031a4958193439150919541))).map Grid.toRows)
private def box27758_7_gram50_run0 : Option (Grid 12) := box27758_7_gram50_run0Rows.map Grid.ofRows
private theorem box27758_7_gram50_run0_eq : (box27758_7_gram46_right.bind (run row27758Orientation.signs 13 0xa0626053609465939053534150414031a4958193439150919541)) = box27758_7_gram50_run0 := by decide +kernel

private theorem box27758_7_gram50_run : box27758_7_gram46_right.bind (run row27758Orientation.signs 13 0xa0626053609465939053534150414031a4958193439150919541) = box27758_7_gram50_run0 :=
  box27758_7_gram50_run0_eq

private def box27758_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram50_run0 0 0 4 6 (-59512556932131) false).map Grid.toRows)
private def box27758_7_gram50_left : Option (Grid 12) := box27758_7_gram50_leftRows.map Grid.ofRows
private theorem box27758_7_gram50_left_eq : splitChild? row27758Orientation.signs box27758_7_gram50_run0 0 0 4 6 (-59512556932131) false = box27758_7_gram50_left := by decide +kernel

private def box27758_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram50_run0 0 0 4 6 (-59512556932131) true).map Grid.toRows)
private def box27758_7_gram50_right : Option (Grid 12) := box27758_7_gram50_rightRows.map Grid.ofRows
private theorem box27758_7_gram50_right_eq : splitChild? row27758Orientation.signs box27758_7_gram50_run0 0 0 4 6 (-59512556932131) true = box27758_7_gram50_right := by decide +kernel

private def box27758_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram50_left.bind (run row27758Orientation.signs 5 0xa061a165654061946094))).map Grid.toRows)
private def box27758_7_gram51_run0 : Option (Grid 12) := box27758_7_gram51_run0Rows.map Grid.ofRows
private theorem box27758_7_gram51_run0_eq : (box27758_7_gram50_left.bind (run row27758Orientation.signs 5 0xa061a165654061946094)) = box27758_7_gram51_run0 := by decide +kernel

private theorem box27758_7_gram51_run : box27758_7_gram50_left.bind (run row27758Orientation.signs 5 0xa061a165654061946094) = box27758_7_gram51_run0 :=
  box27758_7_gram51_run0_eq

private def box27758_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram51_run0 0 0 1 9 (118977976176447) false).map Grid.toRows)
private def box27758_7_gram51_left : Option (Grid 12) := box27758_7_gram51_leftRows.map Grid.ofRows
private theorem box27758_7_gram51_left_eq : splitChild? row27758Orientation.signs box27758_7_gram51_run0 0 0 1 9 (118977976176447) false = box27758_7_gram51_left := by decide +kernel

private def box27758_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram51_run0 0 0 1 9 (118977976176447) true).map Grid.toRows)
private def box27758_7_gram51_right : Option (Grid 12) := box27758_7_gram51_rightRows.map Grid.ofRows
private theorem box27758_7_gram51_right_eq : splitChild? row27758Orientation.signs box27758_7_gram51_run0 0 0 1 9 (118977976176447) true = box27758_7_gram51_right := by decide +kernel

private def box27758_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram51_left.bind (run row27758Orientation.signs 22 0x50a660a5a0856094a0848593a0628091a061a84153414031a450a495a1656594849381934391509195419031))).map Grid.toRows)
private def box27758_7_gram52_run0 : Option (Grid 12) := box27758_7_gram52_run0Rows.map Grid.ofRows
private theorem box27758_7_gram52_run0_eq : (box27758_7_gram51_left.bind (run row27758Orientation.signs 22 0x50a660a5a0856094a0848593a0628091a061a84153414031a450a495a1656594849381934391509195419031)) = box27758_7_gram52_run0 := by decide +kernel

private theorem box27758_7_gram52_run : box27758_7_gram51_left.bind (run row27758Orientation.signs 22 0x50a660a5a0856094a0848593a0628091a061a84153414031a450a495a1656594849381934391509195419031) = box27758_7_gram52_run0 :=
  box27758_7_gram52_run0_eq

def box27758_7_gram52 : Tree 12 := .close 22 0x50a660a5a0856094a0848593a0628091a061a84153414031a450a495a1656594849381934391509195419031
private theorem box27758_7_gram52_checked : box27758_7_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram52_run (by decide +kernel)

private def box27758_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram51_right.bind (run row27758Orientation.signs 19 0x50a660a5a085a084a062a061a84185416541a450a495a1656194609484918091509195419031))).map Grid.toRows)
private def box27758_7_gram53_run0 : Option (Grid 12) := box27758_7_gram53_run0Rows.map Grid.ofRows
private theorem box27758_7_gram53_run0_eq : (box27758_7_gram51_right.bind (run row27758Orientation.signs 19 0x50a660a5a085a084a062a061a84185416541a450a495a1656194609484918091509195419031)) = box27758_7_gram53_run0 := by decide +kernel

private theorem box27758_7_gram53_run : box27758_7_gram51_right.bind (run row27758Orientation.signs 19 0x50a660a5a085a084a062a061a84185416541a450a495a1656194609484918091509195419031) = box27758_7_gram53_run0 :=
  box27758_7_gram53_run0_eq

def box27758_7_gram53 : Tree 12 := .close 19 0x50a660a5a085a084a062a061a84185416541a450a495a1656194609484918091509195419031
private theorem box27758_7_gram53_checked : box27758_7_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram53_run (by decide +kernel)

def box27758_7_gram51 : Tree 12 := .split 5 0xa061a165654061946094 1 9 (118977976176447) box27758_7_gram52 box27758_7_gram53
private theorem box27758_7_gram51_checked : box27758_7_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram51_run box27758_7_gram51_left_eq box27758_7_gram51_right_eq box27758_7_gram52_checked box27758_7_gram53_checked

private def box27758_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram50_right.bind (run row27758Orientation.signs 25 0x85a686a5a861a841a4506540a165869460946184859365938493a06153415041403165404396a16586946394619460946540))).map Grid.toRows)
private def box27758_7_gram54_run0 : Option (Grid 12) := box27758_7_gram54_run0Rows.map Grid.ofRows
private theorem box27758_7_gram54_run0_eq : (box27758_7_gram50_right.bind (run row27758Orientation.signs 25 0x85a686a5a861a841a4506540a165869460946184859365938493a06153415041403165404396a16586946394619460946540)) = box27758_7_gram54_run0 := by decide +kernel

private theorem box27758_7_gram54_run : box27758_7_gram50_right.bind (run row27758Orientation.signs 25 0x85a686a5a861a841a4506540a165869460946184859365938493a06153415041403165404396a16586946394619460946540) = box27758_7_gram54_run0 :=
  box27758_7_gram54_run0_eq

def box27758_7_gram54 : Tree 12 := .close 25 0x85a686a5a861a841a4506540a165869460946184859365938493a06153415041403165404396a16586946394619460946540
private theorem box27758_7_gram54_checked : box27758_7_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram54_run (by decide +kernel)

def box27758_7_gram50 : Tree 12 := .split 13 0xa0626053609465939053534150414031a4958193439150919541 4 6 (-59512556932131) box27758_7_gram51 box27758_7_gram54
private theorem box27758_7_gram50_checked : box27758_7_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram50_run box27758_7_gram50_left_eq box27758_7_gram50_right_eq box27758_7_gram51_checked box27758_7_gram54_checked

def box27758_7_gram46 : Tree 12 := .split 0 0x0 1 9 (109226265707833) box27758_7_gram47 box27758_7_gram50
private theorem box27758_7_gram46_checked : box27758_7_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box27758_7_gram46_run box27758_7_gram46_left_eq box27758_7_gram46_right_eq box27758_7_gram47_checked box27758_7_gram50_checked

private def box27758_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram45_right.bind (run row27758Orientation.signs 8 0x52406094659353415041403143968694))).map Grid.toRows)
private def box27758_7_gram55_run0 : Option (Grid 12) := box27758_7_gram55_run0Rows.map Grid.ofRows
private theorem box27758_7_gram55_run0_eq : (box27758_7_gram45_right.bind (run row27758Orientation.signs 8 0x52406094659353415041403143968694)) = box27758_7_gram55_run0 := by decide +kernel

private theorem box27758_7_gram55_run : box27758_7_gram45_right.bind (run row27758Orientation.signs 8 0x52406094659353415041403143968694) = box27758_7_gram55_run0 :=
  box27758_7_gram55_run0_eq

private def box27758_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram55_run0 0 0 1 9 (109226265707833) false).map Grid.toRows)
private def box27758_7_gram55_left : Option (Grid 12) := box27758_7_gram55_leftRows.map Grid.ofRows
private theorem box27758_7_gram55_left_eq : splitChild? row27758Orientation.signs box27758_7_gram55_run0 0 0 1 9 (109226265707833) false = box27758_7_gram55_left := by decide +kernel

private def box27758_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_7_gram55_run0 0 0 1 9 (109226265707833) true).map Grid.toRows)
private def box27758_7_gram55_right : Option (Grid 12) := box27758_7_gram55_rightRows.map Grid.ofRows
private theorem box27758_7_gram55_right_eq : splitChild? row27758Orientation.signs box27758_7_gram55_run0 0 0 1 9 (109226265707833) true = box27758_7_gram55_right := by decide +kernel

private def box27758_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram55_left.bind (run row27758Orientation.signs 32 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a950325095406540a165526390536053a0628091a06132509540654052a6a165869460946184659390536053849153414031654061986394819360939053439150919541))).map Grid.toRows)
private def box27758_7_gram56_run0 : Option (Grid 12) := box27758_7_gram56_run0Rows.map Grid.ofRows
private theorem box27758_7_gram56_run0_eq : (box27758_7_gram55_left.bind (run row27758Orientation.signs 32 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a950325095406540a165526390536053a0628091a06132509540654052a6a165869460946184659390536053849153414031654061986394819360939053439150919541)) = box27758_7_gram56_run0 := by decide +kernel

private def box27758_7_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram56_run0.bind (run row27758Orientation.signs 26 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a9503250))).map Grid.toRows)
private def box27758_7_gram56_run32 : Option (Grid 12) := box27758_7_gram56_run32Rows.map Grid.ofRows
private theorem box27758_7_gram56_run32_eq : (box27758_7_gram56_run0.bind (run row27758Orientation.signs 26 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a9503250)) = box27758_7_gram56_run32 := by decide +kernel

private theorem box27758_7_gram56_run : box27758_7_gram55_left.bind (run row27758Orientation.signs 58 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a950325095406540a165526390536053a0628091a06132509540654052a6a165869460946184659390536053849153414031654061986394819360939053439150919541) = box27758_7_gram56_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a950325095406540a165526390536053a0628091a06132509540654052a6a165869460946184659390536053849153414031654061986394819360939053439150919541 box27758_7_gram56_run0_eq (box27758_7_gram56_run32_eq)

def box27758_7_gram56 : Tree 12 := .close 58 0xa950951050a9a098a98686a5a864a0648091a8218490a950a450213085a6a896a2968296a495a16585939253a062a061a950325095406540a165526390536053a0628091a06132509540654052a6a165869460946184659390536053849153414031654061986394819360939053439150919541
private theorem box27758_7_gram56_checked : box27758_7_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_7_gram56_run (by decide +kernel)

private def box27758_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_7_gram55_right.bind (run row27758Orientation.signs 14 0x85a6a896869485936593849353416540604343915091409195419031))).map Grid.toRows)
private def box27758_7_gram57_run0 : Option (Grid 12) := box27758_7_gram57_run0Rows.map Grid.ofRows
private theorem box27758_7_gram57_run0_eq : (box27758_7_gram55_right.bind (run row27758Orientation.signs 14 0x85a6a896869485936593849353416540604343915091409195419031)) = box27758_7_gram57_run0 := by decide +kernel

private theorem box27758_7_gram57_run : box27758_7_gram55_right.bind (run row27758Orientation.signs 14 0x85a6a896869485936593849353416540604343915091409195419031) = box27758_7_gram57_run0 :=
  box27758_7_gram57_run0_eq

def box27758_7_gram57 : Tree 12 := .close 14 0x85a6a896869485936593849353416540604343915091409195419031
private theorem box27758_7_gram57_checked : box27758_7_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box27758_7_gram57_run (by decide +kernel)

def box27758_7_gram55 : Tree 12 := .split 8 0x52406094659353415041403143968694 1 9 (109226265707833) box27758_7_gram56 box27758_7_gram57
private theorem box27758_7_gram55_checked : box27758_7_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram55_run box27758_7_gram55_left_eq box27758_7_gram55_right_eq box27758_7_gram56_checked box27758_7_gram57_checked

def box27758_7_gram45 : Tree 12 := .split 3 0x619343915091 4 6 (-48187109742758) box27758_7_gram46 box27758_7_gram55
private theorem box27758_7_gram45_checked : box27758_7_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram45_run box27758_7_gram45_left_eq box27758_7_gram45_right_eq box27758_7_gram46_checked box27758_7_gram55_checked

def box27758_7_gram39 : Tree 12 := .split 0 0x0 1 9 (89722844770605) box27758_7_gram40 box27758_7_gram45
theorem box27758_7_gram39_checked : box27758_7_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_7_gram39_run box27758_7_gram39_left_eq box27758_7_gram39_right_eq box27758_7_gram40_checked box27758_7_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
