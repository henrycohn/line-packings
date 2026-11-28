module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box20212_6_start : Option (Grid 12) := box20212_6_startRows.map Grid.ofRows
private theorem box20212_6_start_eq : (some (angleStart row20212Pattern row20212Cuts (206373934487043, 206743370393976))) = box20212_6_start := by decide +kernel

private def box20212_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_start.bind (run row20212Orientation.signs 28 0x925393414321324021304321324021304253405143215021324021304253432132402130321042534321213032109385ba71214021303210))).map Grid.toRows)
private def box20212_6_gram0_run0 : Option (Grid 12) := box20212_6_gram0_run0Rows.map Grid.ofRows
private theorem box20212_6_gram0_run0_eq : (box20212_6_start.bind (run row20212Orientation.signs 28 0x925393414321324021304321324021304253405143215021324021304253432132402130321042534321213032109385ba71214021303210)) = box20212_6_gram0_run0 := by decide +kernel

private theorem box20212_6_gram0_run : box20212_6_start.bind (run row20212Orientation.signs 28 0x925393414321324021304321324021304253405143215021324021304253432132402130321042534321213032109385ba71214021303210) = box20212_6_gram0_run0 :=
  box20212_6_gram0_run0_eq

private def box20212_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_6_gram0_run0 0 0 5 6 (79974914501076) false).map Grid.toRows)
private def box20212_6_gram0_left : Option (Grid 12) := box20212_6_gram0_leftRows.map Grid.ofRows
private theorem box20212_6_gram0_left_eq : splitChild? row20212Orientation.signs box20212_6_gram0_run0 0 0 5 6 (79974914501076) false = box20212_6_gram0_left := by decide +kernel

private def box20212_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_6_gram0_run0 0 0 5 6 (79974914501076) true).map Grid.toRows)
private def box20212_6_gram0_right : Option (Grid 12) := box20212_6_gram0_rightRows.map Grid.ofRows
private theorem box20212_6_gram0_right_eq : splitChild? row20212Orientation.signs box20212_6_gram0_run0 0 0 5 6 (79974914501076) true = box20212_6_gram0_right := by decide +kernel

private def box20212_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram0_left.bind (run row20212Orientation.signs 32 0x924191439342934192414321213042539143934243213240214021304051934143215021324021402130425340514321502132402140213040514321502132402130425343213240214021309265425340514321502132402130))).map Grid.toRows)
private def box20212_6_gram1_run0 : Option (Grid 12) := box20212_6_gram1_run0Rows.map Grid.ofRows
private theorem box20212_6_gram1_run0_eq : (box20212_6_gram0_left.bind (run row20212Orientation.signs 32 0x924191439342934192414321213042539143934243213240214021304051934143215021324021402130425340514321502132402140213040514321502132402130425343213240214021309265425340514321502132402130)) = box20212_6_gram1_run0 := by decide +kernel

private def box20212_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram1_run0.bind (run row20212Orientation.signs 13 0x9241914393429341924143212130425391439342432132402140))).map Grid.toRows)
private def box20212_6_gram1_run32 : Option (Grid 12) := box20212_6_gram1_run32Rows.map Grid.ofRows
private theorem box20212_6_gram1_run32_eq : (box20212_6_gram1_run0.bind (run row20212Orientation.signs 13 0x9241914393429341924143212130425391439342432132402140)) = box20212_6_gram1_run32 := by decide +kernel

private theorem box20212_6_gram1_run : box20212_6_gram0_left.bind (run row20212Orientation.signs 45 0x924191439342934192414321213042539143934243213240214021304051934143215021324021402130425340514321502132402140213040514321502132402130425343213240214021309265425340514321502132402130) = box20212_6_gram1_run32 :=
  run_from_eq row20212Orientation.signs 32 13 0x924191439342934192414321213042539143934243213240214021304051934143215021324021402130425340514321502132402140213040514321502132402130425343213240214021309265425340514321502132402130 box20212_6_gram1_run0_eq (box20212_6_gram1_run32_eq)

private def box20212_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_6_gram1_run32 0 0 5 6 (50560757986928) false).map Grid.toRows)
private def box20212_6_gram1_left : Option (Grid 12) := box20212_6_gram1_leftRows.map Grid.ofRows
private theorem box20212_6_gram1_left_eq : splitChild? row20212Orientation.signs box20212_6_gram1_run32 0 0 5 6 (50560757986928) false = box20212_6_gram1_left := by decide +kernel

private def box20212_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_6_gram1_run32 0 0 5 6 (50560757986928) true).map Grid.toRows)
private def box20212_6_gram1_right : Option (Grid 12) := box20212_6_gram1_rightRows.map Grid.ofRows
private theorem box20212_6_gram1_right_eq : splitChild? row20212Orientation.signs box20212_6_gram1_run32 0 0 5 6 (50560757986928) true = box20212_6_gram1_right := by decide +kernel

private def box20212_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram1_left.bind (run row20212Orientation.signs 3 0x914393429265))).map Grid.toRows)
private def box20212_6_gram2_run0 : Option (Grid 12) := box20212_6_gram2_run0Rows.map Grid.ofRows
private theorem box20212_6_gram2_run0_eq : (box20212_6_gram1_left.bind (run row20212Orientation.signs 3 0x914393429265)) = box20212_6_gram2_run0 := by decide +kernel

private theorem box20212_6_gram2_run : box20212_6_gram1_left.bind (run row20212Orientation.signs 3 0x914393429265) = box20212_6_gram2_run0 :=
  box20212_6_gram2_run0_eq

private def box20212_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_6_gram2_run0 0 0 1 2 (77756585422044) false).map Grid.toRows)
private def box20212_6_gram2_left : Option (Grid 12) := box20212_6_gram2_leftRows.map Grid.ofRows
private theorem box20212_6_gram2_left_eq : splitChild? row20212Orientation.signs box20212_6_gram2_run0 0 0 1 2 (77756585422044) false = box20212_6_gram2_left := by decide +kernel

private def box20212_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_6_gram2_run0 0 0 1 2 (77756585422044) true).map Grid.toRows)
private def box20212_6_gram2_right : Option (Grid 12) := box20212_6_gram2_rightRows.map Grid.ofRows
private theorem box20212_6_gram2_right_eq : splitChild? row20212Orientation.signs box20212_6_gram2_run0 0 0 1 2 (77756585422044) true = box20212_6_gram2_right := by decide +kernel

private def box20212_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram2_left.bind (run row20212Orientation.signs 8 0x53626395935495626352924153214321))).map Grid.toRows)
private def box20212_6_gram3_run0 : Option (Grid 12) := box20212_6_gram3_run0Rows.map Grid.ofRows
private theorem box20212_6_gram3_run0_eq : (box20212_6_gram2_left.bind (run row20212Orientation.signs 8 0x53626395935495626352924153214321)) = box20212_6_gram3_run0 := by decide +kernel

private theorem box20212_6_gram3_run : box20212_6_gram2_left.bind (run row20212Orientation.signs 8 0x53626395935495626352924153214321) = box20212_6_gram3_run0 :=
  box20212_6_gram3_run0_eq

def box20212_6_gram3 : Tree 12 := .close 8 0x53626395935495626352924153214321
private theorem box20212_6_gram3_checked : box20212_6_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_6_gram3_run (by decide +kernel)

private def box20212_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram2_right.bind (run row20212Orientation.signs 32 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a261605140519241632143215021849021306194425390629042643260323240632063956152605293419241532143215021213063a7a342934291423240a2964253a9424051b9419241b42143215021))).map Grid.toRows)
private def box20212_6_gram4_run0 : Option (Grid 12) := box20212_6_gram4_run0Rows.map Grid.ofRows
private theorem box20212_6_gram4_run0_eq : (box20212_6_gram2_right.bind (run row20212Orientation.signs 32 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a261605140519241632143215021849021306194425390629042643260323240632063956152605293419241532143215021213063a7a342934291423240a2964253a9424051b9419241b42143215021)) = box20212_6_gram4_run0 := by decide +kernel

private def box20212_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram4_run0.bind (run row20212Orientation.signs 32 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a2616051405192416321432150218490))).map Grid.toRows)
private def box20212_6_gram4_run32 : Option (Grid 12) := box20212_6_gram4_run32Rows.map Grid.ofRows
private theorem box20212_6_gram4_run32_eq : (box20212_6_gram4_run0.bind (run row20212Orientation.signs 32 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a2616051405192416321432150218490)) = box20212_6_gram4_run32 := by decide +kernel

private def box20212_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram4_run32.bind (run row20212Orientation.signs 32 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b1))).map Grid.toRows)
private def box20212_6_gram4_run64 : Option (Grid 12) := box20212_6_gram4_run64Rows.map Grid.ofRows
private theorem box20212_6_gram4_run64_eq : (box20212_6_gram4_run32.bind (run row20212Orientation.signs 32 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b1)) = box20212_6_gram4_run64 := by decide +kernel

private def box20212_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram4_run64.bind (run row20212Orientation.signs 11 0xb2535362b35263b993b8b39853b775b6b296b376b695))).map Grid.toRows)
private def box20212_6_gram4_run96 : Option (Grid 12) := box20212_6_gram4_run96Rows.map Grid.ofRows
private theorem box20212_6_gram4_run96_eq : (box20212_6_gram4_run64.bind (run row20212Orientation.signs 11 0xb2535362b35263b993b8b39853b775b6b296b376b695)) = box20212_6_gram4_run96 := by decide +kernel

private theorem box20212_6_gram4_run : box20212_6_gram2_right.bind (run row20212Orientation.signs 107 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a261605140519241632143215021849021306194425390629042643260323240632063956152605293419241532143215021213063a7a342934291423240a2964253a9424051b9419241b42143215021) = box20212_6_gram4_run96 :=
  run_from_eq row20212Orientation.signs 32 75 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a261605140519241632143215021849021306194425390629042643260323240632063956152605293419241532143215021213063a7a342934291423240a2964253a9424051b9419241b42143215021 box20212_6_gram4_run0_eq (run_from_eq row20212Orientation.signs 32 43 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a2616051405192416321432150218490 box20212_6_gram4_run32_eq (run_from_eq row20212Orientation.signs 32 11 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b1 box20212_6_gram4_run64_eq (box20212_6_gram4_run96_eq)))

def box20212_6_gram4 : Tree 12 := .close 107 0xb2535362b35263b993b8b39853b775b6b296b376b6956395b9659365938475636372b352653272b1b6a176a1b2a1ba71ba61a2618490b9802130b69563959365619493848043637290626152b05265326432713272b176a1b2a1a261605163218490b9803240632072b59265619475637263804390626152b05290426532643276a1b2a17561a261605140519241632143215021849021306194425390629042643260323240632063956152605293419241532143215021213063a7a342934291423240a2964253a9424051b9419241b42143215021
private theorem box20212_6_gram4_checked : box20212_6_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box20212_6_gram4_run (by decide +kernel)

def box20212_6_gram2 : Tree 12 := .split 3 0x914393429265 1 2 (77756585422044) box20212_6_gram3 box20212_6_gram4
private theorem box20212_6_gram2_checked : box20212_6_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_6_gram2_run box20212_6_gram2_left_eq box20212_6_gram2_right_eq box20212_6_gram3_checked box20212_6_gram4_checked

private def box20212_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram1_right.bind (run row20212Orientation.signs 6 0x914291329265915492539562))).map Grid.toRows)
private def box20212_6_gram5_run0 : Option (Grid 12) := box20212_6_gram5_run0Rows.map Grid.ofRows
private theorem box20212_6_gram5_run0_eq : (box20212_6_gram1_right.bind (run row20212Orientation.signs 6 0x914291329265915492539562)) = box20212_6_gram5_run0 := by decide +kernel

private theorem box20212_6_gram5_run : box20212_6_gram1_right.bind (run row20212Orientation.signs 6 0x914291329265915492539562) = box20212_6_gram5_run0 :=
  box20212_6_gram5_run0_eq

def box20212_6_gram5 : Tree 12 := .close 6 0x914291329265915492539562
private theorem box20212_6_gram5_checked : box20212_6_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_6_gram5_run (by decide +kernel)

def box20212_6_gram1 : Tree 12 := .split 45 0x924191439342934192414321213042539143934243213240214021304051934143215021324021402130425340514321502132402140213040514321502132402130425343213240214021309265425340514321502132402130 5 6 (50560757986928) box20212_6_gram2 box20212_6_gram5
private theorem box20212_6_gram1_checked : box20212_6_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_6_gram1_run box20212_6_gram1_left_eq box20212_6_gram1_right_eq box20212_6_gram2_checked box20212_6_gram5_checked

private def box20212_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_6_gram0_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_6_gram6_run0 : Option (Grid 12) := box20212_6_gram6_run0Rows.map Grid.ofRows
private theorem box20212_6_gram6_run0_eq : (box20212_6_gram0_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_6_gram6_run0 := by decide +kernel

private theorem box20212_6_gram6_run : box20212_6_gram0_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_6_gram6_run0 :=
  box20212_6_gram6_run0_eq

def box20212_6_gram6 : Tree 12 := .close 1 0x9562
private theorem box20212_6_gram6_checked : box20212_6_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_6_gram6_run (by decide +kernel)

def box20212_6_gram0 : Tree 12 := .split 28 0x925393414321324021304321324021304253405143215021324021304253432132402130321042534321213032109385ba71214021303210 5 6 (79974914501076) box20212_6_gram1 box20212_6_gram6
private theorem box20212_6_gram0_checked : box20212_6_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_6_start = true :=
  Tree.checkToFrom_split_eq box20212_6_gram0_run box20212_6_gram0_left_eq box20212_6_gram0_right_eq box20212_6_gram1_checked box20212_6_gram6_checked

def box20212_6 : CoherenceTree 12 := .box box20212_6_gram0

theorem box20212_6_checked : box20212_6.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box20212_6_gram0)
    box20212_6_start_eq box20212_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
