module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box00.Bounds

/-! # Gram checks for row 21995 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram0_left.bind (run row21995Orientation.signs 6 0x502121303210718521303210))).map Grid.toRows)
private def box21995_0_gram1_run0 : Option (Grid 12) := box21995_0_gram1_run0Rows.map Grid.ofRows
private theorem box21995_0_gram1_run0_eq : (box21995_0_gram0_left.bind (run row21995Orientation.signs 6 0x502121303210718521303210)) = box21995_0_gram1_run0 := by decide +kernel

private theorem box21995_0_gram1_run : box21995_0_gram0_left.bind (run row21995Orientation.signs 6 0x502121303210718521303210) = box21995_0_gram1_run0 :=
  box21995_0_gram1_run0_eq

private def box21995_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram1_run0 0 0 1 11 (61246738316794) false).map Grid.toRows)
private def box21995_0_gram1_left : Option (Grid 12) := box21995_0_gram1_leftRows.map Grid.ofRows
private theorem box21995_0_gram1_left_eq : splitChild? row21995Orientation.signs box21995_0_gram1_run0 0 0 1 11 (61246738316794) false = box21995_0_gram1_left := by decide +kernel

private def box21995_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram1_run0 0 0 1 11 (61246738316794) true).map Grid.toRows)
private def box21995_0_gram1_right : Option (Grid 12) := box21995_0_gram1_rightRows.map Grid.ofRows
private theorem box21995_0_gram1_right_eq : splitChild? row21995Orientation.signs box21995_0_gram1_run0 0 0 1 11 (61246738316794) true = box21995_0_gram1_right := by decide +kernel

private def box21995_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram1_left.bind (run row21995Orientation.signs 1 0xb751))).map Grid.toRows)
private def box21995_0_gram2_run0 : Option (Grid 12) := box21995_0_gram2_run0Rows.map Grid.ofRows
private theorem box21995_0_gram2_run0_eq : (box21995_0_gram1_left.bind (run row21995Orientation.signs 1 0xb751)) = box21995_0_gram2_run0 := by decide +kernel

private theorem box21995_0_gram2_run : box21995_0_gram1_left.bind (run row21995Orientation.signs 1 0xb751) = box21995_0_gram2_run0 :=
  box21995_0_gram2_run0_eq

private def box21995_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram2_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box21995_0_gram2_left : Option (Grid 12) := box21995_0_gram2_leftRows.map Grid.ofRows
private theorem box21995_0_gram2_left_eq : splitChild? row21995Orientation.signs box21995_0_gram2_run0 0 0 0 5 (160921300411226) false = box21995_0_gram2_left := by decide +kernel

private def box21995_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram2_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box21995_0_gram2_right : Option (Grid 12) := box21995_0_gram2_rightRows.map Grid.ofRows
private theorem box21995_0_gram2_right_eq : splitChild? row21995Orientation.signs box21995_0_gram2_run0 0 0 0 5 (160921300411226) true = box21995_0_gram2_right := by decide +kernel

private def box21995_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram2_left.bind (run row21995Orientation.signs 32 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a481537153805370535021b490615021508530213053103210a1b8a8b773857185b0527532b781b2515021215081302130532032107385b2838253715380537532502121505310))).map Grid.toRows)
private def box21995_0_gram3_run0 : Option (Grid 12) := box21995_0_gram3_run0Rows.map Grid.ofRows
private theorem box21995_0_gram3_run0_eq : (box21995_0_gram2_left.bind (run row21995Orientation.signs 32 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a481537153805370535021b490615021508530213053103210a1b8a8b773857185b0527532b781b2515021215081302130532032107385b2838253715380537532502121505310)) = box21995_0_gram3_run0 := by decide +kernel

private def box21995_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram3_run0.bind (run row21995Orientation.signs 18 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a4815371538053))).map Grid.toRows)
private def box21995_0_gram3_run32 : Option (Grid 12) := box21995_0_gram3_run32Rows.map Grid.ofRows
private theorem box21995_0_gram3_run32_eq : (box21995_0_gram3_run0.bind (run row21995Orientation.signs 18 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a4815371538053)) = box21995_0_gram3_run32 := by decide +kernel

private theorem box21995_0_gram3_run : box21995_0_gram2_left.bind (run row21995Orientation.signs 50 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a481537153805370535021b490615021508530213053103210a1b8a8b773857185b0527532b781b2515021215081302130532032107385b2838253715380537532502121505310) = box21995_0_gram3_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a481537153805370535021b490615021508530213053103210a1b8a8b773857185b0527532b781b2515021215081302130532032107385b2838253715380537532502121505310 box21995_0_gram3_run0_eq (box21995_0_gram3_run32_eq)

def box21995_0_gram3 : Tree 12 := .close 50 0xa1646193637276b1b781b690a690b64081303210a1b8a0877385b1a491a481537153805370535021b490615021508530213053103210a1b8a8b773857185b0527532b781b2515021215081302130532032107385b2838253715380537532502121505310
private theorem box21995_0_gram3_checked : box21995_0_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram3_run (by decide +kernel)

private def box21995_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram2_right.bind (run row21995Orientation.signs 3 0x718571537532))).map Grid.toRows)
private def box21995_0_gram4_run0 : Option (Grid 12) := box21995_0_gram4_run0Rows.map Grid.ofRows
private theorem box21995_0_gram4_run0_eq : (box21995_0_gram2_right.bind (run row21995Orientation.signs 3 0x718571537532)) = box21995_0_gram4_run0 := by decide +kernel

private theorem box21995_0_gram4_run : box21995_0_gram2_right.bind (run row21995Orientation.signs 3 0x718571537532) = box21995_0_gram4_run0 :=
  box21995_0_gram4_run0_eq

private def box21995_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram4_run0 0 0 1 11 (37428308195352) false).map Grid.toRows)
private def box21995_0_gram4_left : Option (Grid 12) := box21995_0_gram4_leftRows.map Grid.ofRows
private theorem box21995_0_gram4_left_eq : splitChild? row21995Orientation.signs box21995_0_gram4_run0 0 0 1 11 (37428308195352) false = box21995_0_gram4_left := by decide +kernel

private def box21995_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram4_run0 0 0 1 11 (37428308195352) true).map Grid.toRows)
private def box21995_0_gram4_right : Option (Grid 12) := box21995_0_gram4_rightRows.map Grid.ofRows
private theorem box21995_0_gram4_right_eq : splitChild? row21995Orientation.signs box21995_0_gram4_run0 0 0 1 11 (37428308195352) true = box21995_0_gram4_right := by decide +kernel

private def box21995_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram4_left.bind (run row21995Orientation.signs 9 0x90a4a051a541a1b8a8b7a1b581b554b1b781))).map Grid.toRows)
private def box21995_0_gram5_run0 : Option (Grid 12) := box21995_0_gram5_run0Rows.map Grid.ofRows
private theorem box21995_0_gram5_run0_eq : (box21995_0_gram4_left.bind (run row21995Orientation.signs 9 0x90a4a051a541a1b8a8b7a1b581b554b1b781)) = box21995_0_gram5_run0 := by decide +kernel

private theorem box21995_0_gram5_run : box21995_0_gram4_left.bind (run row21995Orientation.signs 9 0x90a4a051a541a1b8a8b7a1b581b554b1b781) = box21995_0_gram5_run0 :=
  box21995_0_gram5_run0_eq

def box21995_0_gram5 : Tree 12 := .close 9 0x90a4a051a541a1b8a8b7a1b581b554b1b781
private theorem box21995_0_gram5_checked : box21995_0_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram5_run (by decide +kernel)

private def box21995_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram4_right.bind (run row21995Orientation.signs 8 0xb1a4a1b8b1a4b490a1b8a8b7b781b051))).map Grid.toRows)
private def box21995_0_gram6_run0 : Option (Grid 12) := box21995_0_gram6_run0Rows.map Grid.ofRows
private theorem box21995_0_gram6_run0_eq : (box21995_0_gram4_right.bind (run row21995Orientation.signs 8 0xb1a4a1b8b1a4b490a1b8a8b7b781b051)) = box21995_0_gram6_run0 := by decide +kernel

private theorem box21995_0_gram6_run : box21995_0_gram4_right.bind (run row21995Orientation.signs 8 0xb1a4a1b8b1a4b490a1b8a8b7b781b051) = box21995_0_gram6_run0 :=
  box21995_0_gram6_run0_eq

def box21995_0_gram6 : Tree 12 := .close 8 0xb1a4a1b8b1a4b490a1b8a8b7b781b051
private theorem box21995_0_gram6_checked : box21995_0_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram6_run (by decide +kernel)

def box21995_0_gram4 : Tree 12 := .split 3 0x718571537532 1 11 (37428308195352) box21995_0_gram5 box21995_0_gram6
private theorem box21995_0_gram4_checked : box21995_0_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram4_run box21995_0_gram4_left_eq box21995_0_gram4_right_eq box21995_0_gram5_checked box21995_0_gram6_checked

def box21995_0_gram2 : Tree 12 := .split 1 0xb751 0 5 (160921300411226) box21995_0_gram3 box21995_0_gram4
private theorem box21995_0_gram2_checked : box21995_0_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram2_run box21995_0_gram2_left_eq box21995_0_gram2_right_eq box21995_0_gram3_checked box21995_0_gram4_checked

private theorem box21995_0_gram7_run : box21995_0_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_0_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_0_gram1_right

private def box21995_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram1_right 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box21995_0_gram7_left : Option (Grid 12) := box21995_0_gram7_leftRows.map Grid.ofRows
private theorem box21995_0_gram7_left_eq : splitChild? row21995Orientation.signs box21995_0_gram1_right 0 0 0 5 (160921300411226) false = box21995_0_gram7_left := by decide +kernel

private def box21995_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram1_right 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box21995_0_gram7_right : Option (Grid 12) := box21995_0_gram7_rightRows.map Grid.ofRows
private theorem box21995_0_gram7_right_eq : splitChild? row21995Orientation.signs box21995_0_gram1_right 0 0 0 5 (160921300411226) true = box21995_0_gram7_right := by decide +kernel

private def box21995_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram7_left.bind (run row21995Orientation.signs 32 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b4907450215021305320321073857153753271327032b781b05150212150213053205310321073857185815371537532853150212150213053103210738570537532502121502130532032107385502121505310))).map Grid.toRows)
private def box21995_0_gram8_run0 : Option (Grid 12) := box21995_0_gram8_run0Rows.map Grid.ofRows
private theorem box21995_0_gram8_run0_eq : (box21995_0_gram7_left.bind (run row21995Orientation.signs 32 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b4907450215021305320321073857153753271327032b781b05150212150213053205310321073857185815371537532853150212150213053103210738570537532502121502130532032107385502121505310)) = box21995_0_gram8_run0 := by decide +kernel

private def box21995_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram8_run0.bind (run row21995Orientation.signs 32 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b490745021502130532032107385715375327132))).map Grid.toRows)
private def box21995_0_gram8_run32 : Option (Grid 12) := box21995_0_gram8_run32Rows.map Grid.ofRows
private theorem box21995_0_gram8_run32_eq : (box21995_0_gram8_run0.bind (run row21995Orientation.signs 32 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b490745021502130532032107385715375327132)) = box21995_0_gram8_run32 := by decide +kernel

private def box21995_0_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram8_run32.bind (run row21995Orientation.signs 3 0x81b5b1748153))).map Grid.toRows)
private def box21995_0_gram8_run64 : Option (Grid 12) := box21995_0_gram8_run64Rows.map Grid.ofRows
private theorem box21995_0_gram8_run64_eq : (box21995_0_gram8_run32.bind (run row21995Orientation.signs 3 0x81b5b1748153)) = box21995_0_gram8_run64 := by decide +kernel

private theorem box21995_0_gram8_run : box21995_0_gram7_left.bind (run row21995Orientation.signs 67 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b4907450215021305320321073857153753271327032b781b05150212150213053205310321073857185815371537532853150212150213053103210738570537532502121502130532032107385502121505310) = box21995_0_gram8_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b4907450215021305320321073857153753271327032b781b05150212150213053205310321073857185815371537532853150212150213053103210738570537532502121502130532032107385502121505310 box21995_0_gram8_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b490745021502130532032107385715375327132 box21995_0_gram8_run32_eq (box21995_0_gram8_run64_eq))

def box21995_0_gram8 : Tree 12 := .close 67 0x81b5b174815374b1b781b471b7518531b490b460946053205310321074ba7153607271327032b781b751b051502176b0b690b4907450215021305320321073857153753271327032b781b05150212150213053205310321073857185815371537532853150212150213053103210738570537532502121502130532032107385502121505310
private theorem box21995_0_gram8_checked : box21995_0_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram8_run (by decide +kernel)

private theorem box21995_0_gram9_run : box21995_0_gram7_right.bind (run row21995Orientation.signs 0 0x0) = box21995_0_gram7_right :=
  run_from_zero row21995Orientation.signs 0 box21995_0_gram7_right

private def box21995_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram7_right 0 0 1 11 (85065168438236) false).map Grid.toRows)
private def box21995_0_gram9_left : Option (Grid 12) := box21995_0_gram9_leftRows.map Grid.ofRows
private theorem box21995_0_gram9_left_eq : splitChild? row21995Orientation.signs box21995_0_gram7_right 0 0 1 11 (85065168438236) false = box21995_0_gram9_left := by decide +kernel

private def box21995_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram7_right 0 0 1 11 (85065168438236) true).map Grid.toRows)
private def box21995_0_gram9_right : Option (Grid 12) := box21995_0_gram9_rightRows.map Grid.ofRows
private theorem box21995_0_gram9_right_eq : splitChild? row21995Orientation.signs box21995_0_gram7_right 0 0 1 11 (85065168438236) true = box21995_0_gram9_right := by decide +kernel

private theorem box21995_0_gram10_run : box21995_0_gram9_left.bind (run row21995Orientation.signs 0 0x0) = box21995_0_gram9_left :=
  run_from_zero row21995Orientation.signs 0 box21995_0_gram9_left

private def box21995_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram9_left 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box21995_0_gram10_left : Option (Grid 12) := box21995_0_gram10_leftRows.map Grid.ofRows
private theorem box21995_0_gram10_left_eq : splitChild? row21995Orientation.signs box21995_0_gram9_left 0 0 0 5 (182539309728336) false = box21995_0_gram10_left := by decide +kernel

private def box21995_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram9_left 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box21995_0_gram10_right : Option (Grid 12) := box21995_0_gram10_rightRows.map Grid.ofRows
private theorem box21995_0_gram10_right_eq : splitChild? row21995Orientation.signs box21995_0_gram9_left 0 0 0 5 (182539309728336) true = box21995_0_gram10_right := by decide +kernel

private def box21995_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram10_left.bind (run row21995Orientation.signs 20 0x73857532321086b973857185715321537532b690b490b4602130321073857532b051325021505310))).map Grid.toRows)
private def box21995_0_gram11_run0 : Option (Grid 12) := box21995_0_gram11_run0Rows.map Grid.ofRows
private theorem box21995_0_gram11_run0_eq : (box21995_0_gram10_left.bind (run row21995Orientation.signs 20 0x73857532321086b973857185715321537532b690b490b4602130321073857532b051325021505310)) = box21995_0_gram11_run0 := by decide +kernel

private theorem box21995_0_gram11_run : box21995_0_gram10_left.bind (run row21995Orientation.signs 20 0x73857532321086b973857185715321537532b690b490b4602130321073857532b051325021505310) = box21995_0_gram11_run0 :=
  box21995_0_gram11_run0_eq

private def box21995_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram11_run0 0 0 1 11 (73155953377515) false).map Grid.toRows)
private def box21995_0_gram11_left : Option (Grid 12) := box21995_0_gram11_leftRows.map Grid.ofRows
private theorem box21995_0_gram11_left_eq : splitChild? row21995Orientation.signs box21995_0_gram11_run0 0 0 1 11 (73155953377515) false = box21995_0_gram11_left := by decide +kernel

private def box21995_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram11_run0 0 0 1 11 (73155953377515) true).map Grid.toRows)
private def box21995_0_gram11_right : Option (Grid 12) := box21995_0_gram11_rightRows.map Grid.ofRows
private theorem box21995_0_gram11_right_eq : splitChild? row21995Orientation.signs box21995_0_gram11_run0 0 0 1 11 (73155953377515) true = box21995_0_gram11_right := by decide +kernel

private def box21995_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram11_left.bind (run row21995Orientation.signs 14 0xb0646072703240b1b4a176b0b690b490a1b8a8b7a1b47053b781b051))).map Grid.toRows)
private def box21995_0_gram12_run0 : Option (Grid 12) := box21995_0_gram12_run0Rows.map Grid.ofRows
private theorem box21995_0_gram12_run0_eq : (box21995_0_gram11_left.bind (run row21995Orientation.signs 14 0xb0646072703240b1b4a176b0b690b490a1b8a8b7a1b47053b781b051)) = box21995_0_gram12_run0 := by decide +kernel

private theorem box21995_0_gram12_run : box21995_0_gram11_left.bind (run row21995Orientation.signs 14 0xb0646072703240b1b4a176b0b690b490a1b8a8b7a1b47053b781b051) = box21995_0_gram12_run0 :=
  box21995_0_gram12_run0_eq

def box21995_0_gram12 : Tree 12 := .close 14 0xb0646072703240b1b4a176b0b690b490a1b8a8b7a1b47053b781b051
private theorem box21995_0_gram12_checked : box21995_0_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram12_run (by decide +kernel)

private def box21995_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram11_right.bind (run row21995Orientation.signs 32 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087a1b46072703274b154b1b781548184517451405176b091b0b490b46084ba74baa8b784b67385718571537053a0b27532703286b154b1b781b251b05161b02130))).map Grid.toRows)
private def box21995_0_gram13_run0 : Option (Grid 12) := box21995_0_gram13_run0Rows.map Grid.ofRows
private theorem box21995_0_gram13_run0_eq : (box21995_0_gram11_right.bind (run row21995Orientation.signs 32 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087a1b46072703274b154b1b781548184517451405176b091b0b490b46084ba74baa8b784b67385718571537053a0b27532703286b154b1b781b251b05161b02130)) = box21995_0_gram13_run0 := by decide +kernel

private def box21995_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram13_run0.bind (run row21995Orientation.signs 20 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087))).map Grid.toRows)
private def box21995_0_gram13_run32 : Option (Grid 12) := box21995_0_gram13_run32Rows.map Grid.ofRows
private theorem box21995_0_gram13_run32_eq : (box21995_0_gram13_run0.bind (run row21995Orientation.signs 20 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087)) = box21995_0_gram13_run32 := by decide +kernel

private theorem box21995_0_gram13_run : box21995_0_gram11_right.bind (run row21995Orientation.signs 52 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087a1b46072703274b154b1b781548184517451405176b091b0b490b46084ba74baa8b784b67385718571537053a0b27532703286b154b1b781b251b05161b02130) = box21995_0_gram13_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087a1b46072703274b154b1b781548184517451405176b091b0b490b46084ba74baa8b784b67385718571537053a0b27532703286b154b1b781b251b05161b02130 box21995_0_gram13_run0_eq (box21995_0_gram13_run32_eq)

def box21995_0_gram13 : Tree 12 := .close 52 0xa1b8a187a194a1647164a854a5b154b154818451745176b061b0b690a690b490946074ba84a7a087a1b46072703274b154b1b781548184517451405176b091b0b490b46084ba74baa8b784b67385718571537053a0b27532703286b154b1b781b251b05161b02130
private theorem box21995_0_gram13_checked : box21995_0_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram13_run (by decide +kernel)

def box21995_0_gram11 : Tree 12 := .split 20 0x73857532321086b973857185715321537532b690b490b4602130321073857532b051325021505310 1 11 (73155953377515) box21995_0_gram12 box21995_0_gram13
private theorem box21995_0_gram11_checked : box21995_0_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram11_run box21995_0_gram11_left_eq box21995_0_gram11_right_eq box21995_0_gram12_checked box21995_0_gram13_checked

private def box21995_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram10_right.bind (run row21995Orientation.signs 9 0x825332107385215375323210215321505310))).map Grid.toRows)
private def box21995_0_gram14_run0 : Option (Grid 12) := box21995_0_gram14_run0Rows.map Grid.ofRows
private theorem box21995_0_gram14_run0_eq : (box21995_0_gram10_right.bind (run row21995Orientation.signs 9 0x825332107385215375323210215321505310)) = box21995_0_gram14_run0 := by decide +kernel

private theorem box21995_0_gram14_run : box21995_0_gram10_right.bind (run row21995Orientation.signs 9 0x825332107385215375323210215321505310) = box21995_0_gram14_run0 :=
  box21995_0_gram14_run0_eq

private def box21995_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram14_run0 0 0 1 11 (73155953377515) false).map Grid.toRows)
private def box21995_0_gram14_left : Option (Grid 12) := box21995_0_gram14_leftRows.map Grid.ofRows
private theorem box21995_0_gram14_left_eq : splitChild? row21995Orientation.signs box21995_0_gram14_run0 0 0 1 11 (73155953377515) false = box21995_0_gram14_left := by decide +kernel

private def box21995_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram14_run0 0 0 1 11 (73155953377515) true).map Grid.toRows)
private def box21995_0_gram14_right : Option (Grid 12) := box21995_0_gram14_rightRows.map Grid.ofRows
private theorem box21995_0_gram14_right_eq : splitChild? row21995Orientation.signs box21995_0_gram14_run0 0 0 1 11 (73155953377515) true = box21995_0_gram14_right := by decide +kernel

private def box21995_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram14_left.bind (run row21995Orientation.signs 10 0x7385753273857532b6907385a8b27532b251b051))).map Grid.toRows)
private def box21995_0_gram15_run0 : Option (Grid 12) := box21995_0_gram15_run0Rows.map Grid.ofRows
private theorem box21995_0_gram15_run0_eq : (box21995_0_gram14_left.bind (run row21995Orientation.signs 10 0x7385753273857532b6907385a8b27532b251b051)) = box21995_0_gram15_run0 := by decide +kernel

private theorem box21995_0_gram15_run : box21995_0_gram14_left.bind (run row21995Orientation.signs 10 0x7385753273857532b6907385a8b27532b251b051) = box21995_0_gram15_run0 :=
  box21995_0_gram15_run0_eq

private def box21995_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram15_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box21995_0_gram15_left : Option (Grid 12) := box21995_0_gram15_leftRows.map Grid.ofRows
private theorem box21995_0_gram15_left_eq : splitChild? row21995Orientation.signs box21995_0_gram15_run0 0 0 0 5 (193348314386891) false = box21995_0_gram15_left := by decide +kernel

private def box21995_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram15_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box21995_0_gram15_right : Option (Grid 12) := box21995_0_gram15_rightRows.map Grid.ofRows
private theorem box21995_0_gram15_right_eq : splitChild? row21995Orientation.signs box21995_0_gram15_run0 0 0 0 5 (193348314386891) true = box21995_0_gram15_right := by decide +kernel

private def box21995_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram15_left.bind (run row21995Orientation.signs 18 0xa1b8a8b7a194a164b78191b061b0b690a690a087715380537053a0b2b251b05121505310))).map Grid.toRows)
private def box21995_0_gram16_run0 : Option (Grid 12) := box21995_0_gram16_run0Rows.map Grid.ofRows
private theorem box21995_0_gram16_run0_eq : (box21995_0_gram15_left.bind (run row21995Orientation.signs 18 0xa1b8a8b7a194a164b78191b061b0b690a690a087715380537053a0b2b251b05121505310)) = box21995_0_gram16_run0 := by decide +kernel

private theorem box21995_0_gram16_run : box21995_0_gram15_left.bind (run row21995Orientation.signs 18 0xa1b8a8b7a194a164b78191b061b0b690a690a087715380537053a0b2b251b05121505310) = box21995_0_gram16_run0 :=
  box21995_0_gram16_run0_eq

def box21995_0_gram16 : Tree 12 := .close 18 0xa1b8a8b7a194a164b78191b061b0b690a690a087715380537053a0b2b251b05121505310
private theorem box21995_0_gram16_checked : box21995_0_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram16_run (by decide +kernel)

private def box21995_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram15_right.bind (run row21995Orientation.signs 32 0xa174a16471647453437275327132a6b174b154b142b1b4a14351b251321074baa1b8a8b77385a1b421537532a13254b1a2b1b78143b061b0b4603210a3b8738571532153a8b2a3b275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_0_gram17_run0 : Option (Grid 12) := box21995_0_gram17_run0Rows.map Grid.ofRows
private theorem box21995_0_gram17_run0_eq : (box21995_0_gram15_right.bind (run row21995Orientation.signs 32 0xa174a16471647453437275327132a6b174b154b142b1b4a14351b251321074baa1b8a8b77385a1b421537532a13254b1a2b1b78143b061b0b4603210a3b8738571532153a8b2a3b275327132b351b251b051325021505310)) = box21995_0_gram17_run0 := by decide +kernel

private def box21995_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram17_run0.bind (run row21995Orientation.signs 12 0xa174a16471647453437275327132a6b174b154b142b1b4a1))).map Grid.toRows)
private def box21995_0_gram17_run32 : Option (Grid 12) := box21995_0_gram17_run32Rows.map Grid.ofRows
private theorem box21995_0_gram17_run32_eq : (box21995_0_gram17_run0.bind (run row21995Orientation.signs 12 0xa174a16471647453437275327132a6b174b154b142b1b4a1)) = box21995_0_gram17_run32 := by decide +kernel

private theorem box21995_0_gram17_run : box21995_0_gram15_right.bind (run row21995Orientation.signs 44 0xa174a16471647453437275327132a6b174b154b142b1b4a14351b251321074baa1b8a8b77385a1b421537532a13254b1a2b1b78143b061b0b4603210a3b8738571532153a8b2a3b275327132b351b251b051325021505310) = box21995_0_gram17_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa174a16471647453437275327132a6b174b154b142b1b4a14351b251321074baa1b8a8b77385a1b421537532a13254b1a2b1b78143b061b0b4603210a3b8738571532153a8b2a3b275327132b351b251b051325021505310 box21995_0_gram17_run0_eq (box21995_0_gram17_run32_eq)

def box21995_0_gram17 : Tree 12 := .close 44 0xa174a16471647453437275327132a6b174b154b142b1b4a14351b251321074baa1b8a8b77385a1b421537532a13254b1a2b1b78143b061b0b4603210a3b8738571532153a8b2a3b275327132b351b251b051325021505310
private theorem box21995_0_gram17_checked : box21995_0_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram17_run (by decide +kernel)

def box21995_0_gram15 : Tree 12 := .split 10 0x7385753273857532b6907385a8b27532b251b051 0 5 (193348314386891) box21995_0_gram16 box21995_0_gram17
private theorem box21995_0_gram15_checked : box21995_0_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram15_run box21995_0_gram15_left_eq box21995_0_gram15_right_eq box21995_0_gram16_checked box21995_0_gram17_checked

private def box21995_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram14_right.bind (run row21995Orientation.signs 10 0x7385753254b1b46073857532b69073857532b051))).map Grid.toRows)
private def box21995_0_gram18_run0 : Option (Grid 12) := box21995_0_gram18_run0Rows.map Grid.ofRows
private theorem box21995_0_gram18_run0_eq : (box21995_0_gram14_right.bind (run row21995Orientation.signs 10 0x7385753254b1b46073857532b69073857532b051)) = box21995_0_gram18_run0 := by decide +kernel

private theorem box21995_0_gram18_run : box21995_0_gram14_right.bind (run row21995Orientation.signs 10 0x7385753254b1b46073857532b69073857532b051) = box21995_0_gram18_run0 :=
  box21995_0_gram18_run0_eq

private def box21995_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram18_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box21995_0_gram18_left : Option (Grid 12) := box21995_0_gram18_leftRows.map Grid.ofRows
private theorem box21995_0_gram18_left_eq : splitChild? row21995Orientation.signs box21995_0_gram18_run0 0 0 0 5 (193348314386891) false = box21995_0_gram18_left := by decide +kernel

private def box21995_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram18_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box21995_0_gram18_right : Option (Grid 12) := box21995_0_gram18_rightRows.map Grid.ofRows
private theorem box21995_0_gram18_right_eq : splitChild? row21995Orientation.signs box21995_0_gram18_run0 0 0 0 5 (193348314386891) true = box21995_0_gram18_right := by decide +kernel

private def box21995_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram18_left.bind (run row21995Orientation.signs 22 0xa871a82171baa194a164b78191b061b0b690a690a087715380537053a8b2a0b27132a2b1b251b05121505310))).map Grid.toRows)
private def box21995_0_gram19_run0 : Option (Grid 12) := box21995_0_gram19_run0Rows.map Grid.ofRows
private theorem box21995_0_gram19_run0_eq : (box21995_0_gram18_left.bind (run row21995Orientation.signs 22 0xa871a82171baa194a164b78191b061b0b690a690a087715380537053a8b2a0b27132a2b1b251b05121505310)) = box21995_0_gram19_run0 := by decide +kernel

private theorem box21995_0_gram19_run : box21995_0_gram18_left.bind (run row21995Orientation.signs 22 0xa871a82171baa194a164b78191b061b0b690a690a087715380537053a8b2a0b27132a2b1b251b05121505310) = box21995_0_gram19_run0 :=
  box21995_0_gram19_run0_eq

def box21995_0_gram19 : Tree 12 := .close 22 0xa871a82171baa194a164b78191b061b0b690a690a087715380537053a8b2a0b27132a2b1b251b05121505310
private theorem box21995_0_gram19_checked : box21995_0_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram19_run (by decide +kernel)

private def box21995_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram18_right.bind (run row21995Orientation.signs 32 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b251321074ba76857385a1b4849374532153867276527532713286b165b154b1b781435143b061b0b460321086b9738598b38253215375327132b351b051325021505310))).map Grid.toRows)
private def box21995_0_gram20_run0 : Option (Grid 12) := box21995_0_gram20_run0Rows.map Grid.ofRows
private theorem box21995_0_gram20_run0_eq : (box21995_0_gram18_right.bind (run row21995Orientation.signs 32 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b251321074ba76857385a1b4849374532153867276527532713286b165b154b1b781435143b061b0b460321086b9738598b38253215375327132b351b051325021505310)) = box21995_0_gram20_run0 := by decide +kernel

private def box21995_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram20_run0.bind (run row21995Orientation.signs 31 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b2513210))).map Grid.toRows)
private def box21995_0_gram20_run32 : Option (Grid 12) := box21995_0_gram20_run32Rows.map Grid.ofRows
private theorem box21995_0_gram20_run32_eq : (box21995_0_gram20_run0.bind (run row21995Orientation.signs 31 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b2513210)) = box21995_0_gram20_run32 := by decide +kernel

private theorem box21995_0_gram20_run : box21995_0_gram18_right.bind (run row21995Orientation.signs 63 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b251321074ba76857385a1b4849374532153867276527532713286b165b154b1b781435143b061b0b460321086b9738598b38253215375327132b351b051325021505310) = box21995_0_gram20_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b251321074ba76857385a1b4849374532153867276527532713286b165b154b1b781435143b061b0b460321086b9738598b38253215375327132b351b051325021505310 box21995_0_gram20_run0_eq (box21995_0_gram20_run32_eq)

def box21995_0_gram20 : Tree 12 := .close 63 0x41bab4a7a187b7a4a854a15471545473745343727532743254814281435174ba84a77385716454737453a8b243727532a5b142b1b78184514351b251321074ba76857385a1b4849374532153867276527532713286b165b154b1b781435143b061b0b460321086b9738598b38253215375327132b351b051325021505310
private theorem box21995_0_gram20_checked : box21995_0_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram20_run (by decide +kernel)

def box21995_0_gram18 : Tree 12 := .split 10 0x7385753254b1b46073857532b69073857532b051 0 5 (193348314386891) box21995_0_gram19 box21995_0_gram20
private theorem box21995_0_gram18_checked : box21995_0_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram18_run box21995_0_gram18_left_eq box21995_0_gram18_right_eq box21995_0_gram19_checked box21995_0_gram20_checked

def box21995_0_gram14 : Tree 12 := .split 9 0x825332107385215375323210215321505310 1 11 (73155953377515) box21995_0_gram15 box21995_0_gram18
private theorem box21995_0_gram14_checked : box21995_0_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram14_run box21995_0_gram14_left_eq box21995_0_gram14_right_eq box21995_0_gram15_checked box21995_0_gram18_checked

def box21995_0_gram10 : Tree 12 := .split 0 0x0 0 5 (182539309728336) box21995_0_gram11 box21995_0_gram14
private theorem box21995_0_gram10_checked : box21995_0_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram10_run box21995_0_gram10_left_eq box21995_0_gram10_right_eq box21995_0_gram11_checked box21995_0_gram14_checked

private def box21995_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram9_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_0_gram21_run0 : Option (Grid 12) := box21995_0_gram21_run0Rows.map Grid.ofRows
private theorem box21995_0_gram21_run0_eq : (box21995_0_gram9_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_0_gram21_run0 := by decide +kernel

private theorem box21995_0_gram21_run : box21995_0_gram9_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_0_gram21_run0 :=
  box21995_0_gram21_run0_eq

private def box21995_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram21_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box21995_0_gram21_left : Option (Grid 12) := box21995_0_gram21_leftRows.map Grid.ofRows
private theorem box21995_0_gram21_left_eq : splitChild? row21995Orientation.signs box21995_0_gram21_run0 0 0 0 5 (182539309728336) false = box21995_0_gram21_left := by decide +kernel

private def box21995_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram21_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box21995_0_gram21_right : Option (Grid 12) := box21995_0_gram21_rightRows.map Grid.ofRows
private theorem box21995_0_gram21_right_eq : splitChild? row21995Orientation.signs box21995_0_gram21_run0 0 0 0 5 (182539309728336) true = box21995_0_gram21_right := by decide +kernel

private def box21995_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram21_left.bind (run row21995Orientation.signs 32 0x73857185215375322130321073857532213032107385215375322130321073852153753221303210738521537532213032107385b490b460213032107532b05121505310))).map Grid.toRows)
private def box21995_0_gram22_run0 : Option (Grid 12) := box21995_0_gram22_run0Rows.map Grid.ofRows
private theorem box21995_0_gram22_run0_eq : (box21995_0_gram21_left.bind (run row21995Orientation.signs 32 0x73857185215375322130321073857532213032107385215375322130321073852153753221303210738521537532213032107385b490b460213032107532b05121505310)) = box21995_0_gram22_run0 := by decide +kernel

private def box21995_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram22_run0.bind (run row21995Orientation.signs 2 0x73857185))).map Grid.toRows)
private def box21995_0_gram22_run32 : Option (Grid 12) := box21995_0_gram22_run32Rows.map Grid.ofRows
private theorem box21995_0_gram22_run32_eq : (box21995_0_gram22_run0.bind (run row21995Orientation.signs 2 0x73857185)) = box21995_0_gram22_run32 := by decide +kernel

private theorem box21995_0_gram22_run : box21995_0_gram21_left.bind (run row21995Orientation.signs 34 0x73857185215375322130321073857532213032107385215375322130321073852153753221303210738521537532213032107385b490b460213032107532b05121505310) = box21995_0_gram22_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x73857185215375322130321073857532213032107385215375322130321073852153753221303210738521537532213032107385b490b460213032107532b05121505310 box21995_0_gram22_run0_eq (box21995_0_gram22_run32_eq)

private def box21995_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram22_run32 0 0 1 11 (96974383498957) false).map Grid.toRows)
private def box21995_0_gram22_left : Option (Grid 12) := box21995_0_gram22_leftRows.map Grid.ofRows
private theorem box21995_0_gram22_left_eq : splitChild? row21995Orientation.signs box21995_0_gram22_run32 0 0 1 11 (96974383498957) false = box21995_0_gram22_left := by decide +kernel

private def box21995_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram22_run32 0 0 1 11 (96974383498957) true).map Grid.toRows)
private def box21995_0_gram22_right : Option (Grid 12) := box21995_0_gram22_rightRows.map Grid.ofRows
private theorem box21995_0_gram22_right_eq : splitChild? row21995Orientation.signs box21995_0_gram22_run32 0 0 1 11 (96974383498957) true = box21995_0_gram22_right := by decide +kernel

private def box21995_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram22_left.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b154b1b78154814051b490946074ba84a771858475b7a4753254b1a891b7817451405191b0b490b460745074ba73857185a1b471537532703254b1b781b0513210))).map Grid.toRows)
private def box21995_0_gram23_run0 : Option (Grid 12) := box21995_0_gram23_run0Rows.map Grid.ofRows
private theorem box21995_0_gram23_run0_eq : (box21995_0_gram22_left.bind (run row21995Orientation.signs 32 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b154b1b78154814051b490946074ba84a771858475b7a4753254b1a891b7817451405191b0b490b460745074ba73857185a1b471537532703254b1b781b0513210)) = box21995_0_gram23_run0 := by decide +kernel

private def box21995_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram23_run0.bind (run row21995Orientation.signs 21 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b1))).map Grid.toRows)
private def box21995_0_gram23_run32 : Option (Grid 12) := box21995_0_gram23_run32Rows.map Grid.ofRows
private theorem box21995_0_gram23_run32_eq : (box21995_0_gram23_run0.bind (run row21995Orientation.signs 21 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b1)) = box21995_0_gram23_run32 := by decide +kernel

private theorem box21995_0_gram23_run : box21995_0_gram22_left.bind (run row21995Orientation.signs 53 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b154b1b78154814051b490946074ba84a771858475b7a4753254b1a891b7817451405191b0b490b460745074ba73857185a1b471537532703254b1b781b0513210) = box21995_0_gram23_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b154b1b78154814051b490946074ba84a771858475b7a4753254b1a891b7817451405191b0b490b460745074ba73857185a1b471537532703254b1b781b0513210 box21995_0_gram23_run0_eq (box21995_0_gram23_run32_eq)

def box21995_0_gram23 : Tree 12 := .close 53 0x41baa1b8a8b7a187a1b471b4b7a4a854b75454b15481b45184517451b490946074ba847571b4b7a474b154b1b78154814051b490946074ba84a771858475b7a4753254b1a891b7817451405191b0b490b460745074ba73857185a1b471537532703254b1b781b0513210
private theorem box21995_0_gram23_checked : box21995_0_gram23.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram23_run (by decide +kernel)

private def box21995_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram22_right.bind (run row21995Orientation.signs 28 0x41b5b475b7a474b1b7815471719497627451b4607450921074ba7652b732703265b154b191b061b0b690b490b460b31097837153b251b051))).map Grid.toRows)
private def box21995_0_gram24_run0 : Option (Grid 12) := box21995_0_gram24_run0Rows.map Grid.ofRows
private theorem box21995_0_gram24_run0_eq : (box21995_0_gram22_right.bind (run row21995Orientation.signs 28 0x41b5b475b7a474b1b7815471719497627451b4607450921074ba7652b732703265b154b191b061b0b690b490b460b31097837153b251b051)) = box21995_0_gram24_run0 := by decide +kernel

private theorem box21995_0_gram24_run : box21995_0_gram22_right.bind (run row21995Orientation.signs 28 0x41b5b475b7a474b1b7815471719497627451b4607450921074ba7652b732703265b154b191b061b0b690b490b460b31097837153b251b051) = box21995_0_gram24_run0 :=
  box21995_0_gram24_run0_eq

def box21995_0_gram24 : Tree 12 := .close 28 0x41b5b475b7a474b1b7815471719497627451b4607450921074ba7652b732703265b154b191b061b0b690b490b460b31097837153b251b051
private theorem box21995_0_gram24_checked : box21995_0_gram24.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram24_run (by decide +kernel)

def box21995_0_gram22 : Tree 12 := .split 34 0x73857185215375322130321073857532213032107385215375322130321073852153753221303210738521537532213032107385b490b460213032107532b05121505310 1 11 (96974383498957) box21995_0_gram23 box21995_0_gram24
private theorem box21995_0_gram22_checked : box21995_0_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram22_run box21995_0_gram22_left_eq box21995_0_gram22_right_eq box21995_0_gram23_checked box21995_0_gram24_checked

private def box21995_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram21_right.bind (run row21995Orientation.signs 15 0x321073852153753232107385215375323210738521537532321021505310))).map Grid.toRows)
private def box21995_0_gram25_run0 : Option (Grid 12) := box21995_0_gram25_run0Rows.map Grid.ofRows
private theorem box21995_0_gram25_run0_eq : (box21995_0_gram21_right.bind (run row21995Orientation.signs 15 0x321073852153753232107385215375323210738521537532321021505310)) = box21995_0_gram25_run0 := by decide +kernel

private theorem box21995_0_gram25_run : box21995_0_gram21_right.bind (run row21995Orientation.signs 15 0x321073852153753232107385215375323210738521537532321021505310) = box21995_0_gram25_run0 :=
  box21995_0_gram25_run0_eq

private def box21995_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram25_run0 0 0 1 11 (96974383498957) false).map Grid.toRows)
private def box21995_0_gram25_left : Option (Grid 12) := box21995_0_gram25_leftRows.map Grid.ofRows
private theorem box21995_0_gram25_left_eq : splitChild? row21995Orientation.signs box21995_0_gram25_run0 0 0 1 11 (96974383498957) false = box21995_0_gram25_left := by decide +kernel

private def box21995_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram25_run0 0 0 1 11 (96974383498957) true).map Grid.toRows)
private def box21995_0_gram25_right : Option (Grid 12) := box21995_0_gram25_rightRows.map Grid.ofRows
private theorem box21995_0_gram25_right_eq : splitChild? row21995Orientation.signs box21995_0_gram25_run0 0 0 1 11 (96974383498957) true = box21995_0_gram25_right := by decide +kernel

private def box21995_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram25_left.bind (run row21995Orientation.signs 11 0x7385753254b173857532b690b490b46073857532b051))).map Grid.toRows)
private def box21995_0_gram26_run0 : Option (Grid 12) := box21995_0_gram26_run0Rows.map Grid.ofRows
private theorem box21995_0_gram26_run0_eq : (box21995_0_gram25_left.bind (run row21995Orientation.signs 11 0x7385753254b173857532b690b490b46073857532b051)) = box21995_0_gram26_run0 := by decide +kernel

private theorem box21995_0_gram26_run : box21995_0_gram25_left.bind (run row21995Orientation.signs 11 0x7385753254b173857532b690b490b46073857532b051) = box21995_0_gram26_run0 :=
  box21995_0_gram26_run0_eq

private def box21995_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram26_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box21995_0_gram26_left : Option (Grid 12) := box21995_0_gram26_leftRows.map Grid.ofRows
private theorem box21995_0_gram26_left_eq : splitChild? row21995Orientation.signs box21995_0_gram26_run0 0 0 0 5 (193348314386891) false = box21995_0_gram26_left := by decide +kernel

private def box21995_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram26_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box21995_0_gram26_right : Option (Grid 12) := box21995_0_gram26_rightRows.map Grid.ofRows
private theorem box21995_0_gram26_right_eq : splitChild? row21995Orientation.signs box21995_0_gram26_run0 0 0 0 5 (193348314386891) true = box21995_0_gram26_right := by decide +kernel

private def box21995_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram26_left.bind (run row21995Orientation.signs 32 0x7541543174ba437571b4b7a4b732713274b154b17491b781b46074ba73859783715397627652b7327532713265b192b091b061b0b690b490321073857532b351b251b051325021505310))).map Grid.toRows)
private def box21995_0_gram27_run0 : Option (Grid 12) := box21995_0_gram27_run0Rows.map Grid.ofRows
private theorem box21995_0_gram27_run0_eq : (box21995_0_gram26_left.bind (run row21995Orientation.signs 32 0x7541543174ba437571b4b7a4b732713274b154b17491b781b46074ba73859783715397627652b7327532713265b192b091b061b0b690b490321073857532b351b251b051325021505310)) = box21995_0_gram27_run0 := by decide +kernel

private def box21995_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram27_run0.bind (run row21995Orientation.signs 5 0x7541543174ba437571b4))).map Grid.toRows)
private def box21995_0_gram27_run32 : Option (Grid 12) := box21995_0_gram27_run32Rows.map Grid.ofRows
private theorem box21995_0_gram27_run32_eq : (box21995_0_gram27_run0.bind (run row21995Orientation.signs 5 0x7541543174ba437571b4)) = box21995_0_gram27_run32 := by decide +kernel

private theorem box21995_0_gram27_run : box21995_0_gram26_left.bind (run row21995Orientation.signs 37 0x7541543174ba437571b4b7a4b732713274b154b17491b781b46074ba73859783715397627652b7327532713265b192b091b061b0b690b490321073857532b351b251b051325021505310) = box21995_0_gram27_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x7541543174ba437571b4b7a4b732713274b154b17491b781b46074ba73859783715397627652b7327532713265b192b091b061b0b690b490321073857532b351b251b051325021505310 box21995_0_gram27_run0_eq (box21995_0_gram27_run32_eq)

def box21995_0_gram27 : Tree 12 := .close 37 0x7541543174ba437571b4b7a4b732713274b154b17491b781b46074ba73859783715397627652b7327532713265b192b091b061b0b690b490321073857532b351b251b051325021505310
private theorem box21995_0_gram27_checked : box21995_0_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram27_run (by decide +kernel)

private def box21995_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram26_right.bind (run row21995Orientation.signs 32 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0b6909460321074ba73859283908374538253715321537532713254b1b781435143b0b460b7203210738598b321537532713280b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_0_gram28_run0 : Option (Grid 12) := box21995_0_gram28_run0Rows.map Grid.ofRows
private theorem box21995_0_gram28_run0_eq : (box21995_0_gram26_right.bind (run row21995Orientation.signs 32 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0b6909460321074ba73859283908374538253715321537532713254b1b781435143b0b460b7203210738598b321537532713280b1b351b251b051325021505310)) = box21995_0_gram28_run0 := by decide +kernel

private def box21995_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram28_run0.bind (run row21995Orientation.signs 24 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0))).map Grid.toRows)
private def box21995_0_gram28_run32 : Option (Grid 12) := box21995_0_gram28_run32Rows.map Grid.ofRows
private theorem box21995_0_gram28_run32_eq : (box21995_0_gram28_run0.bind (run row21995Orientation.signs 24 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0)) = box21995_0_gram28_run32 := by decide +kernel

private theorem box21995_0_gram28_run : box21995_0_gram26_right.bind (run row21995Orientation.signs 56 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0b6909460321074ba73859283908374538253715321537532713254b1b781435143b0b460b7203210738598b321537532713280b1b351b251b051325021505310) = box21995_0_gram28_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0b6909460321074ba73859283908374538253715321537532713254b1b781435143b0b460b7203210738598b321537532713280b1b351b251b051325021505310 box21995_0_gram28_run0_eq (box21995_0_gram28_run32_eq)

def box21995_0_gram28 : Tree 12 := .close 56 0x5471745175417431543174ba738543757194978354734372976276527532713265b174b142b1b7814351b25191b061b0b6909460321074ba73859283908374538253715321537532713254b1b781435143b0b460b7203210738598b321537532713280b1b351b251b051325021505310
private theorem box21995_0_gram28_checked : box21995_0_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram28_run (by decide +kernel)

def box21995_0_gram26 : Tree 12 := .split 11 0x7385753254b173857532b690b490b46073857532b051 0 5 (193348314386891) box21995_0_gram27 box21995_0_gram28
private theorem box21995_0_gram26_checked : box21995_0_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram26_run box21995_0_gram26_left_eq box21995_0_gram26_right_eq box21995_0_gram27_checked box21995_0_gram28_checked

private def box21995_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram25_right.bind (run row21995Orientation.signs 11 0x7385753254b1b460738597837532b69073857532b051))).map Grid.toRows)
private def box21995_0_gram29_run0 : Option (Grid 12) := box21995_0_gram29_run0Rows.map Grid.ofRows
private theorem box21995_0_gram29_run0_eq : (box21995_0_gram25_right.bind (run row21995Orientation.signs 11 0x7385753254b1b460738597837532b69073857532b051)) = box21995_0_gram29_run0 := by decide +kernel

private theorem box21995_0_gram29_run : box21995_0_gram25_right.bind (run row21995Orientation.signs 11 0x7385753254b1b460738597837532b69073857532b051) = box21995_0_gram29_run0 :=
  box21995_0_gram29_run0_eq

private def box21995_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram29_run0 0 0 0 5 (193348314386891) false).map Grid.toRows)
private def box21995_0_gram29_left : Option (Grid 12) := box21995_0_gram29_leftRows.map Grid.ofRows
private theorem box21995_0_gram29_left_eq : splitChild? row21995Orientation.signs box21995_0_gram29_run0 0 0 0 5 (193348314386891) false = box21995_0_gram29_left := by decide +kernel

private def box21995_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram29_run0 0 0 0 5 (193348314386891) true).map Grid.toRows)
private def box21995_0_gram29_right : Option (Grid 12) := box21995_0_gram29_rightRows.map Grid.ofRows
private theorem box21995_0_gram29_right_eq : splitChild? row21995Orientation.signs box21995_0_gram29_run0 0 0 0 5 (193348314386891) true = box21995_0_gram29_right := by decide +kernel

private def box21995_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram29_left.bind (run row21995Orientation.signs 30 0x754174ba7194716497837652b7327532713265b1749197b091b061b0b690b490321074ba738571537053b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_0_gram30_run0 : Option (Grid 12) := box21995_0_gram30_run0Rows.map Grid.ofRows
private theorem box21995_0_gram30_run0_eq : (box21995_0_gram29_left.bind (run row21995Orientation.signs 30 0x754174ba7194716497837652b7327532713265b1749197b091b061b0b690b490321074ba738571537053b73275327132b351b251b051325021505310)) = box21995_0_gram30_run0 := by decide +kernel

private theorem box21995_0_gram30_run : box21995_0_gram29_left.bind (run row21995Orientation.signs 30 0x754174ba7194716497837652b7327532713265b1749197b091b061b0b690b490321074ba738571537053b73275327132b351b251b051325021505310) = box21995_0_gram30_run0 :=
  box21995_0_gram30_run0_eq

def box21995_0_gram30 : Tree 12 := .close 30 0x754174ba7194716497837652b7327532713265b1749197b091b061b0b690b490321074ba738571537053b73275327132b351b251b051325021505310
private theorem box21995_0_gram30_checked : box21995_0_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box21995_0_gram30_run (by decide +kernel)

private def box21995_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_gram29_right.bind (run row21995Orientation.signs 29 0x7541543174ba43757194716497835473b75374534351762197b043b091b061b0b46074ba7385b7532153705375327132b351b051325021505310))).map Grid.toRows)
private def box21995_0_gram31_run0 : Option (Grid 12) := box21995_0_gram31_run0Rows.map Grid.ofRows
private theorem box21995_0_gram31_run0_eq : (box21995_0_gram29_right.bind (run row21995Orientation.signs 29 0x7541543174ba43757194716497835473b75374534351762197b043b091b061b0b46074ba7385b7532153705375327132b351b051325021505310)) = box21995_0_gram31_run0 := by decide +kernel

private theorem box21995_0_gram31_run : box21995_0_gram29_right.bind (run row21995Orientation.signs 29 0x7541543174ba43757194716497835473b75374534351762197b043b091b061b0b46074ba7385b7532153705375327132b351b051325021505310) = box21995_0_gram31_run0 :=
  box21995_0_gram31_run0_eq

def box21995_0_gram31 : Tree 12 := .close 29 0x7541543174ba43757194716497835473b75374534351762197b043b091b061b0b46074ba7385b7532153705375327132b351b051325021505310
private theorem box21995_0_gram31_checked : box21995_0_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box21995_0_gram31_run (by decide +kernel)

def box21995_0_gram29 : Tree 12 := .split 11 0x7385753254b1b460738597837532b69073857532b051 0 5 (193348314386891) box21995_0_gram30 box21995_0_gram31
private theorem box21995_0_gram29_checked : box21995_0_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram29_run box21995_0_gram29_left_eq box21995_0_gram29_right_eq box21995_0_gram30_checked box21995_0_gram31_checked

def box21995_0_gram25 : Tree 12 := .split 15 0x321073852153753232107385215375323210738521537532321021505310 1 11 (96974383498957) box21995_0_gram26 box21995_0_gram29
private theorem box21995_0_gram25_checked : box21995_0_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram25_run box21995_0_gram25_left_eq box21995_0_gram25_right_eq box21995_0_gram26_checked box21995_0_gram29_checked

def box21995_0_gram21 : Tree 12 := .split 1 0x98b1 0 5 (182539309728336) box21995_0_gram22 box21995_0_gram25
private theorem box21995_0_gram21_checked : box21995_0_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram21_run box21995_0_gram21_left_eq box21995_0_gram21_right_eq box21995_0_gram22_checked box21995_0_gram25_checked

def box21995_0_gram9 : Tree 12 := .split 0 0x0 1 11 (85065168438236) box21995_0_gram10 box21995_0_gram21
private theorem box21995_0_gram9_checked : box21995_0_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram9_run box21995_0_gram9_left_eq box21995_0_gram9_right_eq box21995_0_gram10_checked box21995_0_gram21_checked

def box21995_0_gram7 : Tree 12 := .split 0 0x0 0 5 (160921300411226) box21995_0_gram8 box21995_0_gram9
private theorem box21995_0_gram7_checked : box21995_0_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_0_gram7_run box21995_0_gram7_left_eq box21995_0_gram7_right_eq box21995_0_gram8_checked box21995_0_gram9_checked

def box21995_0_gram1 : Tree 12 := .split 6 0x502121303210718521303210 1 11 (61246738316794) box21995_0_gram2 box21995_0_gram7
theorem box21995_0_gram1_checked : box21995_0_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_0_gram1_run box21995_0_gram1_left_eq box21995_0_gram1_right_eq box21995_0_gram2_checked box21995_0_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
