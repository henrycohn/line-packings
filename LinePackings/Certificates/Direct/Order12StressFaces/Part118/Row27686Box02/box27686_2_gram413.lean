module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram412_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_2_gram413_run0 : Option (Grid 12) := box27686_2_gram413_run0Rows.map Grid.ofRows
private theorem box27686_2_gram413_run0_eq : (box27686_2_gram412_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_2_gram413_run0 := by decide +kernel

private theorem box27686_2_gram413_run : box27686_2_gram412_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_2_gram413_run0 :=
  box27686_2_gram413_run0_eq

private def box27686_2_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram413_run0 0 0 3 7 (83039566869948) false).map Grid.toRows)
private def box27686_2_gram413_left : Option (Grid 12) := box27686_2_gram413_leftRows.map Grid.ofRows
private theorem box27686_2_gram413_left_eq : splitChild? row27686Orientation.signs box27686_2_gram413_run0 0 0 3 7 (83039566869948) false = box27686_2_gram413_left := by decide +kernel

private def box27686_2_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram413_run0 0 0 3 7 (83039566869948) true).map Grid.toRows)
private def box27686_2_gram413_right : Option (Grid 12) := box27686_2_gram413_rightRows.map Grid.ofRows
private theorem box27686_2_gram413_right_eq : splitChild? row27686Orientation.signs box27686_2_gram413_run0 0 0 3 7 (83039566869948) true = box27686_2_gram413_right := by decide +kernel

private def box27686_2_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram413_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_2_gram414_run0 : Option (Grid 12) := box27686_2_gram414_run0Rows.map Grid.ofRows
private theorem box27686_2_gram414_run0_eq : (box27686_2_gram413_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_2_gram414_run0 := by decide +kernel

private theorem box27686_2_gram414_run : box27686_2_gram413_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_2_gram414_run0 :=
  box27686_2_gram414_run0_eq

private def box27686_2_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram414_run0 0 0 1 7 (-38388397075799) false).map Grid.toRows)
private def box27686_2_gram414_left : Option (Grid 12) := box27686_2_gram414_leftRows.map Grid.ofRows
private theorem box27686_2_gram414_left_eq : splitChild? row27686Orientation.signs box27686_2_gram414_run0 0 0 1 7 (-38388397075799) false = box27686_2_gram414_left := by decide +kernel

private def box27686_2_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram414_run0 0 0 1 7 (-38388397075799) true).map Grid.toRows)
private def box27686_2_gram414_right : Option (Grid 12) := box27686_2_gram414_rightRows.map Grid.ofRows
private theorem box27686_2_gram414_right_eq : splitChild? row27686Orientation.signs box27686_2_gram414_run0 0 0 1 7 (-38388397075799) true = box27686_2_gram414_right := by decide +kernel

private def box27686_2_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram414_left.bind (run row27686Orientation.signs 15 0xa187a18471848174847187418490984084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_2_gram415_run0 : Option (Grid 12) := box27686_2_gram415_run0Rows.map Grid.ofRows
private theorem box27686_2_gram415_run0_eq : (box27686_2_gram414_left.bind (run row27686Orientation.signs 15 0xa187a18471848174847187418490984084a78493807387a1a47143717031)) = box27686_2_gram415_run0 := by decide +kernel

private theorem box27686_2_gram415_run : box27686_2_gram414_left.bind (run row27686Orientation.signs 15 0xa187a18471848174847187418490984084a78493807387a1a47143717031) = box27686_2_gram415_run0 :=
  box27686_2_gram415_run0_eq

def box27686_2_gram415 : Tree 12 := .close 15 0xa187a18471848174847187418490984084a78493807387a1a47143717031
private theorem box27686_2_gram415_checked : box27686_2_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram415_run (by decide +kernel)

private def box27686_2_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram414_right.bind (run row27686Orientation.signs 10 0x2130321021303210217332102130321021738471))).map Grid.toRows)
private def box27686_2_gram416_run0 : Option (Grid 12) := box27686_2_gram416_run0Rows.map Grid.ofRows
private theorem box27686_2_gram416_run0_eq : (box27686_2_gram414_right.bind (run row27686Orientation.signs 10 0x2130321021303210217332102130321021738471)) = box27686_2_gram416_run0 := by decide +kernel

private theorem box27686_2_gram416_run : box27686_2_gram414_right.bind (run row27686Orientation.signs 10 0x2130321021303210217332102130321021738471) = box27686_2_gram416_run0 :=
  box27686_2_gram416_run0_eq

private def box27686_2_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram416_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram416_left : Option (Grid 12) := box27686_2_gram416_leftRows.map Grid.ofRows
private theorem box27686_2_gram416_left_eq : splitChild? row27686Orientation.signs box27686_2_gram416_run0 0 0 1 10 (38388397075799) false = box27686_2_gram416_left := by decide +kernel

private def box27686_2_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram416_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram416_right : Option (Grid 12) := box27686_2_gram416_rightRows.map Grid.ofRows
private theorem box27686_2_gram416_right_eq : splitChild? row27686Orientation.signs box27686_2_gram416_run0 0 0 1 10 (38388397075799) true = box27686_2_gram416_right := by decide +kernel

private def box27686_2_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram416_left.bind (run row27686Orientation.signs 7 0x637284a77653637287a175a1a471))).map Grid.toRows)
private def box27686_2_gram417_run0 : Option (Grid 12) := box27686_2_gram417_run0Rows.map Grid.ofRows
private theorem box27686_2_gram417_run0_eq : (box27686_2_gram416_left.bind (run row27686Orientation.signs 7 0x637284a77653637287a175a1a471)) = box27686_2_gram417_run0 := by decide +kernel

private theorem box27686_2_gram417_run : box27686_2_gram416_left.bind (run row27686Orientation.signs 7 0x637284a77653637287a175a1a471) = box27686_2_gram417_run0 :=
  box27686_2_gram417_run0_eq

private def box27686_2_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram417_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram417_left : Option (Grid 12) := box27686_2_gram417_leftRows.map Grid.ofRows
private theorem box27686_2_gram417_left_eq : splitChild? row27686Orientation.signs box27686_2_gram417_run0 0 0 3 7 (70909319857051) false = box27686_2_gram417_left := by decide +kernel

private def box27686_2_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram417_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram417_right : Option (Grid 12) := box27686_2_gram417_rightRows.map Grid.ofRows
private theorem box27686_2_gram417_right_eq : splitChild? row27686Orientation.signs box27686_2_gram417_run0 0 0 3 7 (70909319857051) true = box27686_2_gram417_right := by decide +kernel

private def box27686_2_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram417_left.bind (run row27686Orientation.signs 32 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781408163718490918098402130632032106187b184b783b18381738073765363726072703287a184a14081849021303210b3a881732173807376537032a3717031))).map Grid.toRows)
private def box27686_2_gram418_run0 : Option (Grid 12) := box27686_2_gram418_run0Rows.map Grid.ofRows
private theorem box27686_2_gram418_run0_eq : (box27686_2_gram417_left.bind (run row27686Orientation.signs 32 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781408163718490918098402130632032106187b184b783b18381738073765363726072703287a184a14081849021303210b3a881732173807376537032a3717031)) = box27686_2_gram418_run0 := by decide +kernel

private def box27686_2_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram418_run0.bind (run row27686Orientation.signs 32 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781))).map Grid.toRows)
private def box27686_2_gram418_run32 : Option (Grid 12) := box27686_2_gram418_run32Rows.map Grid.ofRows
private theorem box27686_2_gram418_run32_eq : (box27686_2_gram418_run0.bind (run row27686Orientation.signs 32 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781)) = box27686_2_gram418_run32 := by decide +kernel

private def box27686_2_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram418_run32.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_2_gram418_run64 : Option (Grid 12) := box27686_2_gram418_run64Rows.map Grid.ofRows
private theorem box27686_2_gram418_run64_eq : (box27686_2_gram418_run32.bind (run row27686Orientation.signs 1 0x3210)) = box27686_2_gram418_run64 := by decide +kernel

private theorem box27686_2_gram418_run : box27686_2_gram417_left.bind (run row27686Orientation.signs 65 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781408163718490918098402130632032106187b184b783b18381738073765363726072703287a184a14081849021303210b3a881732173807376537032a3717031) = box27686_2_gram418_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781408163718490918098402130632032106187b184b783b18381738073765363726072703287a184a14081849021303210b3a881732173807376537032a3717031 box27686_2_gram418_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781 box27686_2_gram418_run32_eq (box27686_2_gram418_run64_eq))

def box27686_2_gram418 : Tree 12 := .close 65 0x32103287218782b671949783b2838673827381736372763287a16371984021303210b3a8ba876187218782b6719491749783b283867382736372763287a184a1b781408163718490918098402130632032106187b184b783b18381738073765363726072703287a184a14081849021303210b3a881732173807376537032a3717031
private theorem box27686_2_gram418_checked : box27686_2_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram418_run (by decide +kernel)

private def box27686_2_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram417_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a48140818490321063b996b8984086402130321064a581738073a653637254a1a481408187a184a1a4818490983021303210b3a8b78381732173807376536072a3717031))).map Grid.toRows)
private def box27686_2_gram419_run0 : Option (Grid 12) := box27686_2_gram419_run0Rows.map Grid.ofRows
private theorem box27686_2_gram419_run0_eq : (box27686_2_gram417_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a48140818490321063b996b8984086402130321064a581738073a653637254a1a481408187a184a1a4818490983021303210b3a8b78381732173807376536072a3717031)) = box27686_2_gram419_run0 := by decide +kernel

private def box27686_2_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram419_run0.bind (run row27686Orientation.signs 24 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a4814081))).map Grid.toRows)
private def box27686_2_gram419_run32 : Option (Grid 12) := box27686_2_gram419_run32Rows.map Grid.ofRows
private theorem box27686_2_gram419_run32_eq : (box27686_2_gram419_run0.bind (run row27686Orientation.signs 24 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a4814081)) = box27686_2_gram419_run32 := by decide +kernel

private theorem box27686_2_gram419_run : box27686_2_gram417_right.bind (run row27686Orientation.signs 56 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a48140818490321063b996b8984086402130321064a581738073a653637254a1a481408187a184a1a4818490983021303210b3a8b78381732173807376536072a3717031) = box27686_2_gram419_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a48140818490321063b996b8984086402130321064a581738073a653637254a1a481408187a184a1a4818490983021303210b3a8b78381732173807376536072a3717031 box27686_2_gram419_run0_eq (box27686_2_gram419_run32_eq)

def box27686_2_gram419 : Tree 12 := .close 56 0x32103287218782b6b27686737632b7816387b184b183763263718640618764a5a6536372763287a184a154a1a48140818490321063b996b8984086402130321064a581738073a653637254a1a481408187a184a1a4818490983021303210b3a8b78381732173807376536072a3717031
private theorem box27686_2_gram419_checked : box27686_2_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram419_run (by decide +kernel)

def box27686_2_gram417 : Tree 12 := .split 7 0x637284a77653637287a175a1a471 3 7 (70909319857051) box27686_2_gram418 box27686_2_gram419
private theorem box27686_2_gram417_checked : box27686_2_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram416_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram417_run box27686_2_gram417_left_eq box27686_2_gram417_right_eq box27686_2_gram418_checked box27686_2_gram419_checked

private def box27686_2_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram416_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_2_gram420_run0 : Option (Grid 12) := box27686_2_gram420_run0Rows.map Grid.ofRows
private theorem box27686_2_gram420_run0_eq : (box27686_2_gram416_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram420_run0 := by decide +kernel

private theorem box27686_2_gram420_run : box27686_2_gram416_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram420_run0 :=
  box27686_2_gram420_run0_eq

private def box27686_2_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram420_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram420_left : Option (Grid 12) := box27686_2_gram420_leftRows.map Grid.ofRows
private theorem box27686_2_gram420_left_eq : splitChild? row27686Orientation.signs box27686_2_gram420_run0 0 0 3 7 (70909319857051) false = box27686_2_gram420_left := by decide +kernel

private def box27686_2_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram420_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram420_right : Option (Grid 12) := box27686_2_gram420_rightRows.map Grid.ofRows
private theorem box27686_2_gram420_right_eq : splitChild? row27686Orientation.signs box27686_2_gram420_run0 0 0 3 7 (70909319857051) true = box27686_2_gram420_right := by decide +kernel

private def box27686_2_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram420_left.bind (run row27686Orientation.signs 7 0x87a1213032109783827381732173))).map Grid.toRows)
private def box27686_2_gram421_run0 : Option (Grid 12) := box27686_2_gram421_run0Rows.map Grid.ofRows
private theorem box27686_2_gram421_run0_eq : (box27686_2_gram420_left.bind (run row27686Orientation.signs 7 0x87a1213032109783827381732173)) = box27686_2_gram421_run0 := by decide +kernel

private theorem box27686_2_gram421_run : box27686_2_gram420_left.bind (run row27686Orientation.signs 7 0x87a1213032109783827381732173) = box27686_2_gram421_run0 :=
  box27686_2_gram421_run0_eq

private def box27686_2_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram421_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram421_left : Option (Grid 12) := box27686_2_gram421_leftRows.map Grid.ofRows
private theorem box27686_2_gram421_left_eq : splitChild? row27686Orientation.signs box27686_2_gram421_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram421_left := by decide +kernel

private def box27686_2_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram421_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram421_right : Option (Grid 12) := box27686_2_gram421_rightRows.map Grid.ofRows
private theorem box27686_2_gram421_right_eq : splitChild? row27686Orientation.signs box27686_2_gram421_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram421_right := by decide +kernel

private def box27686_2_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram421_left.bind (run row27686Orientation.signs 14 0x917497839183817387a1987197319180917497838173807398717031))).map Grid.toRows)
private def box27686_2_gram422_run0 : Option (Grid 12) := box27686_2_gram422_run0Rows.map Grid.ofRows
private theorem box27686_2_gram422_run0_eq : (box27686_2_gram421_left.bind (run row27686Orientation.signs 14 0x917497839183817387a1987197319180917497838173807398717031)) = box27686_2_gram422_run0 := by decide +kernel

private theorem box27686_2_gram422_run : box27686_2_gram421_left.bind (run row27686Orientation.signs 14 0x917497839183817387a1987197319180917497838173807398717031) = box27686_2_gram422_run0 :=
  box27686_2_gram422_run0_eq

def box27686_2_gram422 : Tree 12 := .close 14 0x917497839183817387a1987197319180917497838173807398717031
private theorem box27686_2_gram422_checked : box27686_2_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram422_run (by decide +kernel)

private def box27686_2_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram421_right.bind (run row27686Orientation.signs 30 0x856286528621528686a561a58265857382735273a6538672635287a18571537182712130632032105273817321737653607275a1a371537170316320))).map Grid.toRows)
private def box27686_2_gram423_run0 : Option (Grid 12) := box27686_2_gram423_run0Rows.map Grid.ofRows
private theorem box27686_2_gram423_run0_eq : (box27686_2_gram421_right.bind (run row27686Orientation.signs 30 0x856286528621528686a561a58265857382735273a6538672635287a18571537182712130632032105273817321737653607275a1a371537170316320)) = box27686_2_gram423_run0 := by decide +kernel

private theorem box27686_2_gram423_run : box27686_2_gram421_right.bind (run row27686Orientation.signs 30 0x856286528621528686a561a58265857382735273a6538672635287a18571537182712130632032105273817321737653607275a1a371537170316320) = box27686_2_gram423_run0 :=
  box27686_2_gram423_run0_eq

def box27686_2_gram423 : Tree 12 := .close 30 0x856286528621528686a561a58265857382735273a6538672635287a18571537182712130632032105273817321737653607275a1a371537170316320
private theorem box27686_2_gram423_checked : box27686_2_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram423_run (by decide +kernel)

def box27686_2_gram421 : Tree 12 := .split 7 0x87a1213032109783827381732173 1 7 (-26534565652720) box27686_2_gram422 box27686_2_gram423
private theorem box27686_2_gram421_checked : box27686_2_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram421_run box27686_2_gram421_left_eq box27686_2_gram421_right_eq box27686_2_gram422_checked box27686_2_gram423_checked

private def box27686_2_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram420_right.bind (run row27686Orientation.signs 6 0x983021303210807360727031))).map Grid.toRows)
private def box27686_2_gram424_run0 : Option (Grid 12) := box27686_2_gram424_run0Rows.map Grid.ofRows
private theorem box27686_2_gram424_run0_eq : (box27686_2_gram420_right.bind (run row27686Orientation.signs 6 0x983021303210807360727031)) = box27686_2_gram424_run0 := by decide +kernel

private theorem box27686_2_gram424_run : box27686_2_gram420_right.bind (run row27686Orientation.signs 6 0x983021303210807360727031) = box27686_2_gram424_run0 :=
  box27686_2_gram424_run0_eq

private def box27686_2_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram424_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram424_left : Option (Grid 12) := box27686_2_gram424_leftRows.map Grid.ofRows
private theorem box27686_2_gram424_left_eq : splitChild? row27686Orientation.signs box27686_2_gram424_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram424_left := by decide +kernel

private def box27686_2_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram424_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram424_right : Option (Grid 12) := box27686_2_gram424_rightRows.map Grid.ofRows
private theorem box27686_2_gram424_right_eq : splitChild? row27686Orientation.signs box27686_2_gram424_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram424_right := by decide +kernel

private def box27686_2_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram424_left.bind (run row27686Orientation.signs 25 0x874184909810719491748193978391838173807387a184a14081903184909180981084a7917497838173807387a1a4717031))).map Grid.toRows)
private def box27686_2_gram425_run0 : Option (Grid 12) := box27686_2_gram425_run0Rows.map Grid.ofRows
private theorem box27686_2_gram425_run0_eq : (box27686_2_gram424_left.bind (run row27686Orientation.signs 25 0x874184909810719491748193978391838173807387a184a14081903184909180981084a7917497838173807387a1a4717031)) = box27686_2_gram425_run0 := by decide +kernel

private theorem box27686_2_gram425_run : box27686_2_gram424_left.bind (run row27686Orientation.signs 25 0x874184909810719491748193978391838173807387a184a14081903184909180981084a7917497838173807387a1a4717031) = box27686_2_gram425_run0 :=
  box27686_2_gram425_run0_eq

def box27686_2_gram425 : Tree 12 := .close 25 0x874184909810719491748193978391838173807387a184a14081903184909180981084a7917497838173807387a1a4717031
private theorem box27686_2_gram425_checked : box27686_2_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram425_run (by decide +kernel)

private def box27686_2_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram424_right.bind (run row27686Orientation.signs 32 0x63212130321063872186867561758265867352636182867263727632321063a886a561a5a685826585738273a65386726352857121306320321082735273607287a153712130321081732173765375a1a371537170316320))).map Grid.toRows)
private def box27686_2_gram426_run0 : Option (Grid 12) := box27686_2_gram426_run0Rows.map Grid.ofRows
private theorem box27686_2_gram426_run0_eq : (box27686_2_gram424_right.bind (run row27686Orientation.signs 32 0x63212130321063872186867561758265867352636182867263727632321063a886a561a5a685826585738273a65386726352857121306320321082735273607287a153712130321081732173765375a1a371537170316320)) = box27686_2_gram426_run0 := by decide +kernel

private def box27686_2_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram426_run0.bind (run row27686Orientation.signs 12 0x632121303210638721868675617582658673526361828672))).map Grid.toRows)
private def box27686_2_gram426_run32 : Option (Grid 12) := box27686_2_gram426_run32Rows.map Grid.ofRows
private theorem box27686_2_gram426_run32_eq : (box27686_2_gram426_run0.bind (run row27686Orientation.signs 12 0x632121303210638721868675617582658673526361828672)) = box27686_2_gram426_run32 := by decide +kernel

private theorem box27686_2_gram426_run : box27686_2_gram424_right.bind (run row27686Orientation.signs 44 0x63212130321063872186867561758265867352636182867263727632321063a886a561a5a685826585738273a65386726352857121306320321082735273607287a153712130321081732173765375a1a371537170316320) = box27686_2_gram426_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63212130321063872186867561758265867352636182867263727632321063a886a561a5a685826585738273a65386726352857121306320321082735273607287a153712130321081732173765375a1a371537170316320 box27686_2_gram426_run0_eq (box27686_2_gram426_run32_eq)

def box27686_2_gram426 : Tree 12 := .close 44 0x63212130321063872186867561758265867352636182867263727632321063a886a561a5a685826585738273a65386726352857121306320321082735273607287a153712130321081732173765375a1a371537170316320
private theorem box27686_2_gram426_checked : box27686_2_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram424_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram426_run (by decide +kernel)

def box27686_2_gram424 : Tree 12 := .split 6 0x983021303210807360727031 1 7 (-26534565652720) box27686_2_gram425 box27686_2_gram426
private theorem box27686_2_gram424_checked : box27686_2_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram424_run box27686_2_gram424_left_eq box27686_2_gram424_right_eq box27686_2_gram425_checked box27686_2_gram426_checked

def box27686_2_gram420 : Tree 12 := .split 1 0x75a1 3 7 (70909319857051) box27686_2_gram421 box27686_2_gram424
private theorem box27686_2_gram420_checked : box27686_2_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram416_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram420_run box27686_2_gram420_left_eq box27686_2_gram420_right_eq box27686_2_gram421_checked box27686_2_gram424_checked

def box27686_2_gram416 : Tree 12 := .split 10 0x2130321021303210217332102130321021738471 1 10 (38388397075799) box27686_2_gram417 box27686_2_gram420
private theorem box27686_2_gram416_checked : box27686_2_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram414_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram416_run box27686_2_gram416_left_eq box27686_2_gram416_right_eq box27686_2_gram417_checked box27686_2_gram420_checked

def box27686_2_gram414 : Tree 12 := .split 2 0x98308073 1 7 (-38388397075799) box27686_2_gram415 box27686_2_gram416
private theorem box27686_2_gram414_checked : box27686_2_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram413_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram414_run box27686_2_gram414_left_eq box27686_2_gram414_right_eq box27686_2_gram415_checked box27686_2_gram416_checked

private def box27686_2_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram413_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_2_gram427_run0 : Option (Grid 12) := box27686_2_gram427_run0Rows.map Grid.ofRows
private theorem box27686_2_gram427_run0_eq : (box27686_2_gram413_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_2_gram427_run0 := by decide +kernel

private theorem box27686_2_gram427_run : box27686_2_gram413_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_2_gram427_run0 :=
  box27686_2_gram427_run0_eq

private def box27686_2_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram427_run0 0 0 1 7 (-38388397075799) false).map Grid.toRows)
private def box27686_2_gram427_left : Option (Grid 12) := box27686_2_gram427_leftRows.map Grid.ofRows
private theorem box27686_2_gram427_left_eq : splitChild? row27686Orientation.signs box27686_2_gram427_run0 0 0 1 7 (-38388397075799) false = box27686_2_gram427_left := by decide +kernel

private def box27686_2_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram427_run0 0 0 1 7 (-38388397075799) true).map Grid.toRows)
private def box27686_2_gram427_right : Option (Grid 12) := box27686_2_gram427_rightRows.map Grid.ofRows
private theorem box27686_2_gram427_right_eq : splitChild? row27686Orientation.signs box27686_2_gram427_run0 0 0 1 7 (-38388397075799) true = box27686_2_gram427_right := by decide +kernel

private def box27686_2_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram427_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a1a4717031))).map Grid.toRows)
private def box27686_2_gram428_run0 : Option (Grid 12) := box27686_2_gram428_run0Rows.map Grid.ofRows
private theorem box27686_2_gram428_run0_eq : (box27686_2_gram427_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a1a4717031)) = box27686_2_gram428_run0 := by decide +kernel

private theorem box27686_2_gram428_run : box27686_2_gram427_left.bind (run row27686Orientation.signs 8 0x81748490984084a7807387a1a4717031) = box27686_2_gram428_run0 :=
  box27686_2_gram428_run0_eq

def box27686_2_gram428 : Tree 12 := .close 8 0x81748490984084a7807387a1a4717031
private theorem box27686_2_gram428_checked : box27686_2_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram428_run (by decide +kernel)

private theorem box27686_2_gram429_run : box27686_2_gram427_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram427_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram427_right

private def box27686_2_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram427_right 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram429_left : Option (Grid 12) := box27686_2_gram429_leftRows.map Grid.ofRows
private theorem box27686_2_gram429_left_eq : splitChild? row27686Orientation.signs box27686_2_gram427_right 0 0 1 10 (38388397075799) false = box27686_2_gram429_left := by decide +kernel

private def box27686_2_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram427_right 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram429_right : Option (Grid 12) := box27686_2_gram429_rightRows.map Grid.ofRows
private theorem box27686_2_gram429_right_eq : splitChild? row27686Orientation.signs box27686_2_gram427_right 0 0 1 10 (38388397075799) true = box27686_2_gram429_right := by decide +kernel

private def box27686_2_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram429_left.bind (run row27686Orientation.signs 15 0x7653637287a17081327084a780737653637270818173807387a175a1a471))).map Grid.toRows)
private def box27686_2_gram430_run0 : Option (Grid 12) := box27686_2_gram430_run0Rows.map Grid.ofRows
private theorem box27686_2_gram430_run0_eq : (box27686_2_gram429_left.bind (run row27686Orientation.signs 15 0x7653637287a17081327084a780737653637270818173807387a175a1a471)) = box27686_2_gram430_run0 := by decide +kernel

private theorem box27686_2_gram430_run : box27686_2_gram429_left.bind (run row27686Orientation.signs 15 0x7653637287a17081327084a780737653637270818173807387a175a1a471) = box27686_2_gram430_run0 :=
  box27686_2_gram430_run0_eq

private def box27686_2_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram430_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram430_left : Option (Grid 12) := box27686_2_gram430_leftRows.map Grid.ofRows
private theorem box27686_2_gram430_left_eq : splitChild? row27686Orientation.signs box27686_2_gram430_run0 0 0 3 7 (95169813882844) false = box27686_2_gram430_left := by decide +kernel

private def box27686_2_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram430_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram430_right : Option (Grid 12) := box27686_2_gram430_rightRows.map Grid.ofRows
private theorem box27686_2_gram430_right_eq : splitChild? row27686Orientation.signs box27686_2_gram430_run0 0 0 3 7 (95169813882844) true = box27686_2_gram430_right := by decide +kernel

private def box27686_2_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram430_left.bind (run row27686Orientation.signs 20 0x8490637287a14081327098407653637284a1a4817081849032709830817380737653637270313270))).map Grid.toRows)
private def box27686_2_gram431_run0 : Option (Grid 12) := box27686_2_gram431_run0Rows.map Grid.ofRows
private theorem box27686_2_gram431_run0_eq : (box27686_2_gram430_left.bind (run row27686Orientation.signs 20 0x8490637287a14081327098407653637284a1a4817081849032709830817380737653637270313270)) = box27686_2_gram431_run0 := by decide +kernel

private theorem box27686_2_gram431_run : box27686_2_gram430_left.bind (run row27686Orientation.signs 20 0x8490637287a14081327098407653637284a1a4817081849032709830817380737653637270313270) = box27686_2_gram431_run0 :=
  box27686_2_gram431_run0_eq

private def box27686_2_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram431_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram431_left : Option (Grid 12) := box27686_2_gram431_leftRows.map Grid.ofRows
private theorem box27686_2_gram431_left_eq : splitChild? row27686Orientation.signs box27686_2_gram431_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram431_left := by decide +kernel

private def box27686_2_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram431_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram431_right : Option (Grid 12) := box27686_2_gram431_rightRows.map Grid.ofRows
private theorem box27686_2_gram431_right_eq : splitChild? row27686Orientation.signs box27686_2_gram431_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram431_right := by decide +kernel

private def box27686_2_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram431_left.bind (run row27686Orientation.signs 3 0xa481a4718471))).map Grid.toRows)
private def box27686_2_gram432_run0 : Option (Grid 12) := box27686_2_gram432_run0Rows.map Grid.ofRows
private theorem box27686_2_gram432_run0_eq : (box27686_2_gram431_left.bind (run row27686Orientation.signs 3 0xa481a4718471)) = box27686_2_gram432_run0 := by decide +kernel

private theorem box27686_2_gram432_run : box27686_2_gram431_left.bind (run row27686Orientation.signs 3 0xa481a4718471) = box27686_2_gram432_run0 :=
  box27686_2_gram432_run0_eq

def box27686_2_gram432 : Tree 12 := .close 3 0xa481a4718471
private theorem box27686_2_gram432_checked : box27686_2_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram431_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram432_run (by decide +kernel)

private def box27686_2_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram431_right.bind (run row27686Orientation.signs 32 0x328782b6b253537186403210b398b586528664a5a65363724081547185413270984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_2_gram433_run0 : Option (Grid 12) := box27686_2_gram433_run0Rows.map Grid.ofRows
private theorem box27686_2_gram433_run0_eq : (box27686_2_gram431_right.bind (run row27686Orientation.signs 32 0x328782b6b253537186403210b398b586528664a5a65363724081547185413270984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031)) = box27686_2_gram433_run0 := by decide +kernel

private def box27686_2_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram433_run0.bind (run row27686Orientation.signs 5 0x328782b6b25353718640))).map Grid.toRows)
private def box27686_2_gram433_run32 : Option (Grid 12) := box27686_2_gram433_run32Rows.map Grid.ofRows
private theorem box27686_2_gram433_run32_eq : (box27686_2_gram433_run0.bind (run row27686Orientation.signs 5 0x328782b6b25353718640)) = box27686_2_gram433_run32 := by decide +kernel

private theorem box27686_2_gram433_run : box27686_2_gram431_right.bind (run row27686Orientation.signs 37 0x328782b6b253537186403210b398b586528664a5a65363724081547185413270984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031) = box27686_2_gram433_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x328782b6b253537186403210b398b586528664a5a65363724081547185413270984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031 box27686_2_gram433_run0_eq (box27686_2_gram433_run32_eq)

def box27686_2_gram433 : Tree 12 := .close 37 0x328782b6b253537186403210b398b586528664a5a65363724081547185413270984086402130321064a585738273527321738073a653607287a175a184a1a4715471a371537175417031
private theorem box27686_2_gram433_checked : box27686_2_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram431_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram433_run (by decide +kernel)

def box27686_2_gram431 : Tree 12 := .split 20 0x8490637287a14081327098407653637284a1a4817081849032709830817380737653637270313270 1 7 (-26534565652720) box27686_2_gram432 box27686_2_gram433
private theorem box27686_2_gram431_checked : box27686_2_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram430_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram431_run box27686_2_gram431_left_eq box27686_2_gram431_right_eq box27686_2_gram432_checked box27686_2_gram433_checked

private def box27686_2_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram430_right.bind (run row27686Orientation.signs 32 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a0817081408195419831903180318490439032708640438764a59183817376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270))).map Grid.toRows)
private def box27686_2_gram434_run0 : Option (Grid 12) := box27686_2_gram434_run0Rows.map Grid.ofRows
private theorem box27686_2_gram434_run0_eq : (box27686_2_gram430_right.bind (run row27686Orientation.signs 32 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a0817081408195419831903180318490439032708640438764a59183817376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270)) = box27686_2_gram434_run0 := by decide +kernel

private def box27686_2_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram434_run0.bind (run row27686Orientation.signs 32 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a08170814081954198319031))).map Grid.toRows)
private def box27686_2_gram434_run32 : Option (Grid 12) := box27686_2_gram434_run32Rows.map Grid.ofRows
private theorem box27686_2_gram434_run32_eq : (box27686_2_gram434_run0.bind (run row27686Orientation.signs 32 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a08170814081954198319031)) = box27686_2_gram434_run32 := by decide +kernel

private def box27686_2_gram434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram434_run32.bind (run row27686Orientation.signs 7 0x40866453649043906370864086b9))).map Grid.toRows)
private def box27686_2_gram434_run64 : Option (Grid 12) := box27686_2_gram434_run64Rows.map Grid.ofRows
private theorem box27686_2_gram434_run64_eq : (box27686_2_gram434_run32.bind (run row27686Orientation.signs 7 0x40866453649043906370864086b9)) = box27686_2_gram434_run64 := by decide +kernel

private theorem box27686_2_gram434_run : box27686_2_gram430_right.bind (run row27686Orientation.signs 71 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a0817081408195419831903180318490439032708640438764a59183817376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270) = box27686_2_gram434_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a0817081408195419831903180318490439032708640438764a59183817376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270 box27686_2_gram434_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a08170814081954198319031 box27686_2_gram434_run32_eq (box27686_2_gram434_run64_eq))

def box27686_2_gram434 : Tree 12 := .close 71 0x40866453649043906370864086b996b863874387608764a5a65363726072763254a1a481849032709650864063b996b8b39864a5a65350436372607254a150a1a481a0817081408195419831903180318490439032708640438764a59183817376536372607287a184a154a1a481708140818031849091803270983084738173a073807376536372a37170313270
private theorem box27686_2_gram434_checked : box27686_2_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram434_run (by decide +kernel)

def box27686_2_gram430 : Tree 12 := .split 15 0x7653637287a17081327084a780737653637270818173807387a175a1a471 3 7 (95169813882844) box27686_2_gram431 box27686_2_gram434
private theorem box27686_2_gram430_checked : box27686_2_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram429_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram430_run box27686_2_gram430_left_eq box27686_2_gram430_right_eq box27686_2_gram431_checked box27686_2_gram434_checked

private theorem box27686_2_gram435_run : box27686_2_gram429_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram429_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram429_right

private def box27686_2_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram429_right 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram435_left : Option (Grid 12) := box27686_2_gram435_leftRows.map Grid.ofRows
private theorem box27686_2_gram435_left_eq : splitChild? row27686Orientation.signs box27686_2_gram429_right 0 0 3 7 (95169813882844) false = box27686_2_gram435_left := by decide +kernel

private def box27686_2_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram429_right 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram435_right : Option (Grid 12) := box27686_2_gram435_rightRows.map Grid.ofRows
private theorem box27686_2_gram435_right_eq : splitChild? row27686Orientation.signs box27686_2_gram429_right 0 0 3 7 (95169813882844) true = box27686_2_gram435_right := by decide +kernel

private def box27686_2_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram435_left.bind (run row27686Orientation.signs 3 0x817332707031))).map Grid.toRows)
private def box27686_2_gram436_run0 : Option (Grid 12) := box27686_2_gram436_run0Rows.map Grid.ofRows
private theorem box27686_2_gram436_run0_eq : (box27686_2_gram435_left.bind (run row27686Orientation.signs 3 0x817332707031)) = box27686_2_gram436_run0 := by decide +kernel

private theorem box27686_2_gram436_run : box27686_2_gram435_left.bind (run row27686Orientation.signs 3 0x817332707031) = box27686_2_gram436_run0 :=
  box27686_2_gram436_run0_eq

private def box27686_2_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram436_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram436_left : Option (Grid 12) := box27686_2_gram436_leftRows.map Grid.ofRows
private theorem box27686_2_gram436_left_eq : splitChild? row27686Orientation.signs box27686_2_gram436_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram436_left := by decide +kernel

private def box27686_2_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram436_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram436_right : Option (Grid 12) := box27686_2_gram436_rightRows.map Grid.ofRows
private theorem box27686_2_gram436_right_eq : splitChild? row27686Orientation.signs box27686_2_gram436_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram436_right := by decide +kernel

private def box27686_2_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram436_left.bind (run row27686Orientation.signs 14 0x874184909840817484a140818490984084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_2_gram437_run0 : Option (Grid 12) := box27686_2_gram437_run0Rows.map Grid.ofRows
private theorem box27686_2_gram437_run0_eq : (box27686_2_gram436_left.bind (run row27686Orientation.signs 14 0x874184909840817484a140818490984084a78173807387a1a4717031)) = box27686_2_gram437_run0 := by decide +kernel

private theorem box27686_2_gram437_run : box27686_2_gram436_left.bind (run row27686Orientation.signs 14 0x874184909840817484a140818490984084a78173807387a1a4717031) = box27686_2_gram437_run0 :=
  box27686_2_gram437_run0_eq

def box27686_2_gram437 : Tree 12 := .close 14 0x874184909840817484a140818490984084a78173807387a1a4717031
private theorem box27686_2_gram437_checked : box27686_2_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram437_run (by decide +kernel)

private def box27686_2_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram436_right.bind (run row27686Orientation.signs 17 0x32106072213032108473765353718490983021306320321021738073607275a17031))).map Grid.toRows)
private def box27686_2_gram438_run0 : Option (Grid 12) := box27686_2_gram438_run0Rows.map Grid.ofRows
private theorem box27686_2_gram438_run0_eq : (box27686_2_gram436_right.bind (run row27686Orientation.signs 17 0x32106072213032108473765353718490983021306320321021738073607275a17031)) = box27686_2_gram438_run0 := by decide +kernel

private theorem box27686_2_gram438_run : box27686_2_gram436_right.bind (run row27686Orientation.signs 17 0x32106072213032108473765353718490983021306320321021738073607275a17031) = box27686_2_gram438_run0 :=
  box27686_2_gram438_run0_eq

private def box27686_2_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram438_run0 0 0 1 10 (50242228498878) false).map Grid.toRows)
private def box27686_2_gram438_left : Option (Grid 12) := box27686_2_gram438_leftRows.map Grid.ofRows
private theorem box27686_2_gram438_left_eq : splitChild? row27686Orientation.signs box27686_2_gram438_run0 0 0 1 10 (50242228498878) false = box27686_2_gram438_left := by decide +kernel

private def box27686_2_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram438_run0 0 0 1 10 (50242228498878) true).map Grid.toRows)
private def box27686_2_gram438_right : Option (Grid 12) := box27686_2_gram438_rightRows.map Grid.ofRows
private theorem box27686_2_gram438_right_eq : splitChild? row27686Orientation.signs box27686_2_gram438_run0 0 0 1 10 (50242228498878) true = box27686_2_gram438_right := by decide +kernel

private def box27686_2_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram438_left.bind (run row27686Orientation.signs 28 0x70627651618760876175763263a8a685a6536372615285a15371864064a58573527381738073a653765387a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_2_gram439_run0 : Option (Grid 12) := box27686_2_gram439_run0Rows.map Grid.ofRows
private theorem box27686_2_gram439_run0_eq : (box27686_2_gram438_left.bind (run row27686Orientation.signs 28 0x70627651618760876175763263a8a685a6536372615285a15371864064a58573527381738073a653765387a175a184a154a1a471a3716320)) = box27686_2_gram439_run0 := by decide +kernel

private theorem box27686_2_gram439_run : box27686_2_gram438_left.bind (run row27686Orientation.signs 28 0x70627651618760876175763263a8a685a6536372615285a15371864064a58573527381738073a653765387a175a184a154a1a471a3716320) = box27686_2_gram439_run0 :=
  box27686_2_gram439_run0_eq

def box27686_2_gram439 : Tree 12 := .close 28 0x70627651618760876175763263a8a685a6536372615285a15371864064a58573527381738073a653765387a175a184a154a1a471a3716320
private theorem box27686_2_gram439_checked : box27686_2_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram439_run (by decide +kernel)

private def box27686_2_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram438_right.bind (run row27686Orientation.signs 23 0x32753265526363a886a5a6855273a653635285a153718640632064a585735273817387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_2_gram440_run0 : Option (Grid 12) := box27686_2_gram440_run0Rows.map Grid.ofRows
private theorem box27686_2_gram440_run0_eq : (box27686_2_gram438_right.bind (run row27686Orientation.signs 23 0x32753265526363a886a5a6855273a653635285a153718640632064a585735273817387a175a184a154a1a471a371)) = box27686_2_gram440_run0 := by decide +kernel

private theorem box27686_2_gram440_run : box27686_2_gram438_right.bind (run row27686Orientation.signs 23 0x32753265526363a886a5a6855273a653635285a153718640632064a585735273817387a175a184a154a1a471a371) = box27686_2_gram440_run0 :=
  box27686_2_gram440_run0_eq

def box27686_2_gram440 : Tree 12 := .close 23 0x32753265526363a886a5a6855273a653635285a153718640632064a585735273817387a175a184a154a1a471a371
private theorem box27686_2_gram440_checked : box27686_2_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram438_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram440_run (by decide +kernel)

def box27686_2_gram438 : Tree 12 := .split 17 0x32106072213032108473765353718490983021306320321021738073607275a17031 1 10 (50242228498878) box27686_2_gram439 box27686_2_gram440
private theorem box27686_2_gram438_checked : box27686_2_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram438_run box27686_2_gram438_left_eq box27686_2_gram438_right_eq box27686_2_gram439_checked box27686_2_gram440_checked

def box27686_2_gram436 : Tree 12 := .split 3 0x817332707031 1 7 (-26534565652720) box27686_2_gram437 box27686_2_gram438
private theorem box27686_2_gram436_checked : box27686_2_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram435_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram436_run box27686_2_gram436_left_eq box27686_2_gram436_right_eq box27686_2_gram437_checked box27686_2_gram438_checked

private def box27686_2_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram435_right.bind (run row27686Orientation.signs 10 0x408184738173807387a184909180983080737031))).map Grid.toRows)
private def box27686_2_gram441_run0 : Option (Grid 12) := box27686_2_gram441_run0Rows.map Grid.ofRows
private theorem box27686_2_gram441_run0_eq : (box27686_2_gram435_right.bind (run row27686Orientation.signs 10 0x408184738173807387a184909180983080737031)) = box27686_2_gram441_run0 := by decide +kernel

private theorem box27686_2_gram441_run : box27686_2_gram435_right.bind (run row27686Orientation.signs 10 0x408184738173807387a184909180983080737031) = box27686_2_gram441_run0 :=
  box27686_2_gram441_run0_eq

private def box27686_2_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram441_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram441_left : Option (Grid 12) := box27686_2_gram441_leftRows.map Grid.ofRows
private theorem box27686_2_gram441_left_eq : splitChild? row27686Orientation.signs box27686_2_gram441_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram441_left := by decide +kernel

private def box27686_2_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram441_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram441_right : Option (Grid 12) := box27686_2_gram441_rightRows.map Grid.ofRows
private theorem box27686_2_gram441_right_eq : splitChild? row27686Orientation.signs box27686_2_gram441_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram441_right := by decide +kernel

private def box27686_2_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram441_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_2_gram442_run0 : Option (Grid 12) := box27686_2_gram442_run0Rows.map Grid.ofRows
private theorem box27686_2_gram442_run0_eq : (box27686_2_gram441_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_2_gram442_run0 := by decide +kernel

private theorem box27686_2_gram442_run : box27686_2_gram441_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_2_gram442_run0 :=
  box27686_2_gram442_run0_eq

def box27686_2_gram442 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_2_gram442_checked : box27686_2_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram442_run (by decide +kernel)

private def box27686_2_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram441_right.bind (run row27686Orientation.signs 19 0x607276536320607276536320645140815471537184903270a0738073607275a184a1a4717031))).map Grid.toRows)
private def box27686_2_gram443_run0 : Option (Grid 12) := box27686_2_gram443_run0Rows.map Grid.ofRows
private theorem box27686_2_gram443_run0_eq : (box27686_2_gram441_right.bind (run row27686Orientation.signs 19 0x607276536320607276536320645140815471537184903270a0738073607275a184a1a4717031)) = box27686_2_gram443_run0 := by decide +kernel

private theorem box27686_2_gram443_run : box27686_2_gram441_right.bind (run row27686Orientation.signs 19 0x607276536320607276536320645140815471537184903270a0738073607275a184a1a4717031) = box27686_2_gram443_run0 :=
  box27686_2_gram443_run0_eq

private def box27686_2_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram443_run0 0 0 1 10 (50242228498878) false).map Grid.toRows)
private def box27686_2_gram443_left : Option (Grid 12) := box27686_2_gram443_leftRows.map Grid.ofRows
private theorem box27686_2_gram443_left_eq : splitChild? row27686Orientation.signs box27686_2_gram443_run0 0 0 1 10 (50242228498878) false = box27686_2_gram443_left := by decide +kernel

private def box27686_2_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram443_run0 0 0 1 10 (50242228498878) true).map Grid.toRows)
private def box27686_2_gram443_right : Option (Grid 12) := box27686_2_gram443_rightRows.map Grid.ofRows
private theorem box27686_2_gram443_right_eq : splitChild? row27686Orientation.signs box27686_2_gram443_run0 0 0 1 10 (50242228498878) true = box27686_2_gram443_right := by decide +kernel

private def box27686_2_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram443_left.bind (run row27686Orientation.signs 32 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a9749783918385738273527381738073607287a185a184a1a08170814081537184909840864064a5a983857381738073a653765387a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_2_gram444_run0 : Option (Grid 12) := box27686_2_gram444_run0Rows.map Grid.ofRows
private theorem box27686_2_gram444_run0_eq : (box27686_2_gram443_left.bind (run row27686Orientation.signs 32 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a9749783918385738273527381738073607287a185a184a1a08170814081537184909840864064a5a983857381738073a653765387a175a184a154a1a471a3716320)) = box27686_2_gram444_run0 := by decide +kernel

private def box27686_2_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram444_run0.bind (run row27686Orientation.signs 27 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a974))).map Grid.toRows)
private def box27686_2_gram444_run32 : Option (Grid 12) := box27686_2_gram444_run32Rows.map Grid.ofRows
private theorem box27686_2_gram444_run32_eq : (box27686_2_gram444_run0.bind (run row27686Orientation.signs 27 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a974)) = box27686_2_gram444_run32 := by decide +kernel

private theorem box27686_2_gram444_run : box27686_2_gram443_left.bind (run row27686Orientation.signs 59 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a9749783918385738273527381738073607287a185a184a1a08170814081537184909840864064a5a983857381738073a653765387a175a184a154a1a471a3716320) = box27686_2_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a9749783918385738273527381738073607287a185a184a1a08170814081537184909840864064a5a983857381738073a653765387a175a184a154a1a471a3716320 box27686_2_gram444_run0_eq (box27686_2_gram444_run32_eq)

def box27686_2_gram444 : Tree 12 := .close 59 0x409898b696758675978396536352763287a195a184a14081954197319031637032709840762063b960a996b8b3985286a6858265a9749783918385738273527381738073607287a185a184a1a08170814081537184909840864064a5a983857381738073a653765387a175a184a154a1a471a3716320
private theorem box27686_2_gram444_checked : box27686_2_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram444_run (by decide +kernel)

private def box27686_2_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram443_right.bind (run row27686Orientation.signs 32 0x706260817651618760876175763263a8a69096b8a685a97497837653607285a1a08153719840864064a5a983857381738073a653765387a175a184a1a471a3716320))).map Grid.toRows)
private def box27686_2_gram445_run0 : Option (Grid 12) := box27686_2_gram445_run0Rows.map Grid.ofRows
private theorem box27686_2_gram445_run0_eq : (box27686_2_gram443_right.bind (run row27686Orientation.signs 32 0x706260817651618760876175763263a8a69096b8a685a97497837653607285a1a08153719840864064a5a983857381738073a653765387a175a184a1a471a3716320)) = box27686_2_gram445_run0 := by decide +kernel

private def box27686_2_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram445_run0.bind (run row27686Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27686_2_gram445_run32 : Option (Grid 12) := box27686_2_gram445_run32Rows.map Grid.ofRows
private theorem box27686_2_gram445_run32_eq : (box27686_2_gram445_run0.bind (run row27686Orientation.signs 1 0x7062)) = box27686_2_gram445_run32 := by decide +kernel

private theorem box27686_2_gram445_run : box27686_2_gram443_right.bind (run row27686Orientation.signs 33 0x706260817651618760876175763263a8a69096b8a685a97497837653607285a1a08153719840864064a5a983857381738073a653765387a175a184a1a471a3716320) = box27686_2_gram445_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x706260817651618760876175763263a8a69096b8a685a97497837653607285a1a08153719840864064a5a983857381738073a653765387a175a184a1a471a3716320 box27686_2_gram445_run0_eq (box27686_2_gram445_run32_eq)

def box27686_2_gram445 : Tree 12 := .close 33 0x706260817651618760876175763263a8a69096b8a685a97497837653607285a1a08153719840864064a5a983857381738073a653765387a175a184a1a471a3716320
private theorem box27686_2_gram445_checked : box27686_2_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram445_run (by decide +kernel)

def box27686_2_gram443 : Tree 12 := .split 19 0x607276536320607276536320645140815471537184903270a0738073607275a184a1a4717031 1 10 (50242228498878) box27686_2_gram444 box27686_2_gram445
private theorem box27686_2_gram443_checked : box27686_2_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram443_run box27686_2_gram443_left_eq box27686_2_gram443_right_eq box27686_2_gram444_checked box27686_2_gram445_checked

def box27686_2_gram441 : Tree 12 := .split 10 0x408184738173807387a184909180983080737031 1 7 (-26534565652720) box27686_2_gram442 box27686_2_gram443
private theorem box27686_2_gram441_checked : box27686_2_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram435_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram441_run box27686_2_gram441_left_eq box27686_2_gram441_right_eq box27686_2_gram442_checked box27686_2_gram443_checked

def box27686_2_gram435 : Tree 12 := .split 0 0x0 3 7 (95169813882844) box27686_2_gram436 box27686_2_gram441
private theorem box27686_2_gram435_checked : box27686_2_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram429_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram435_run box27686_2_gram435_left_eq box27686_2_gram435_right_eq box27686_2_gram436_checked box27686_2_gram441_checked

def box27686_2_gram429 : Tree 12 := .split 0 0x0 1 10 (38388397075799) box27686_2_gram430 box27686_2_gram435
private theorem box27686_2_gram429_checked : box27686_2_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram427_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram429_run box27686_2_gram429_left_eq box27686_2_gram429_right_eq box27686_2_gram430_checked box27686_2_gram435_checked

def box27686_2_gram427 : Tree 12 := .split 2 0x84934371 1 7 (-38388397075799) box27686_2_gram428 box27686_2_gram429
private theorem box27686_2_gram427_checked : box27686_2_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram413_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram427_run box27686_2_gram427_left_eq box27686_2_gram427_right_eq box27686_2_gram428_checked box27686_2_gram429_checked

def box27686_2_gram413 : Tree 12 := .split 1 0x87a1 3 7 (83039566869948) box27686_2_gram414 box27686_2_gram427
theorem box27686_2_gram413_checked : box27686_2_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram412_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram413_run box27686_2_gram413_left_eq box27686_2_gram413_right_eq box27686_2_gram414_checked box27686_2_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
