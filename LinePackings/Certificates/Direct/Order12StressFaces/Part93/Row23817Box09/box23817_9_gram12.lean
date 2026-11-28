module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box09.Bounds

/-! # Gram checks for row 23817 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram11_left.bind (run row23817Orientation.signs 4 0x2160605250212160))).map Grid.toRows)
private def box23817_9_gram12_run0 : Option (Grid 12) := box23817_9_gram12_run0Rows.map Grid.ofRows
private theorem box23817_9_gram12_run0_eq : (box23817_9_gram11_left.bind (run row23817Orientation.signs 4 0x2160605250212160)) = box23817_9_gram12_run0 := by decide +kernel

private theorem box23817_9_gram12_run : box23817_9_gram11_left.bind (run row23817Orientation.signs 4 0x2160605250212160) = box23817_9_gram12_run0 :=
  box23817_9_gram12_run0_eq

private def box23817_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram12_run0 0 0 0 7 (152242769361662) false).map Grid.toRows)
private def box23817_9_gram12_left : Option (Grid 12) := box23817_9_gram12_leftRows.map Grid.ofRows
private theorem box23817_9_gram12_left_eq : splitChild? row23817Orientation.signs box23817_9_gram12_run0 0 0 0 7 (152242769361662) false = box23817_9_gram12_left := by decide +kernel

private def box23817_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram12_run0 0 0 0 7 (152242769361662) true).map Grid.toRows)
private def box23817_9_gram12_right : Option (Grid 12) := box23817_9_gram12_rightRows.map Grid.ofRows
private theorem box23817_9_gram12_right_eq : splitChild? row23817Orientation.signs box23817_9_gram12_run0 0 0 0 7 (152242769361662) true = box23817_9_gram12_right := by decide +kernel

private def box23817_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram12_left.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_9_gram13_run0 : Option (Grid 12) := box23817_9_gram13_run0Rows.map Grid.ofRows
private theorem box23817_9_gram13_run0_eq : (box23817_9_gram12_left.bind (run row23817Orientation.signs 1 0x7620)) = box23817_9_gram13_run0 := by decide +kernel

private theorem box23817_9_gram13_run : box23817_9_gram12_left.bind (run row23817Orientation.signs 1 0x7620) = box23817_9_gram13_run0 :=
  box23817_9_gram13_run0_eq

private def box23817_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram13_run0 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23817_9_gram13_left : Option (Grid 12) := box23817_9_gram13_leftRows.map Grid.ofRows
private theorem box23817_9_gram13_left_eq : splitChild? row23817Orientation.signs box23817_9_gram13_run0 0 0 1 2 (71324576779348) false = box23817_9_gram13_left := by decide +kernel

private def box23817_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram13_run0 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23817_9_gram13_right : Option (Grid 12) := box23817_9_gram13_rightRows.map Grid.ofRows
private theorem box23817_9_gram13_right_eq : splitChild? row23817Orientation.signs box23817_9_gram13_run0 0 0 1 2 (71324576779348) true = box23817_9_gram13_right := by decide +kernel

private def box23817_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram13_left.bind (run row23817Orientation.signs 32 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0a6907160a176a076a061a690a176a0729031a2969162a671426192317621716021607620a17691639153635260523251a6417621532150219160712061204210))).map Grid.toRows)
private def box23817_9_gram14_run0 : Option (Grid 12) := box23817_9_gram14_run0Rows.map Grid.ofRows
private theorem box23817_9_gram14_run0_eq : (box23817_9_gram13_left.bind (run row23817Orientation.signs 32 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0a6907160a176a076a061a690a176a0729031a2969162a671426192317621716021607620a17691639153635260523251a6417621532150219160712061204210)) = box23817_9_gram14_run0 := by decide +kernel

private def box23817_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram14_run0.bind (run row23817Orientation.signs 15 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0))).map Grid.toRows)
private def box23817_9_gram14_run32 : Option (Grid 12) := box23817_9_gram14_run32Rows.map Grid.ofRows
private theorem box23817_9_gram14_run32_eq : (box23817_9_gram14_run0.bind (run row23817Orientation.signs 15 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0)) = box23817_9_gram14_run32 := by decide +kernel

private theorem box23817_9_gram14_run : box23817_9_gram13_left.bind (run row23817Orientation.signs 47 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0a6907160a176a076a061a690a176a0729031a2969162a671426192317621716021607620a17691639153635260523251a6417621532150219160712061204210) = box23817_9_gram14_run32 :=
  run_from_eq row23817Orientation.signs 32 15 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0a6907160a176a076a061a690a176a0729031a2969162a671426192317621716021607620a17691639153635260523251a6417621532150219160712061204210 box23817_9_gram14_run0_eq (box23817_9_gram14_run32_eq)

def box23817_9_gram14 : Tree 12 := .close 47 0xa67176a0a6907160762071a6a0769043605276a1a671a0614321502194a0a6907160a176a076a061a690a176a0729031a2969162a671426192317621716021607620a17691639153635260523251a6417621532150219160712061204210
private theorem box23817_9_gram14_checked : box23817_9_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram14_run (by decide +kernel)

private def box23817_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram13_right.bind (run row23817Orientation.signs 27 0xa1769162a6419231a1769162a6419231a1769162a6419231916243214261762192539153635261526052713242515321502171203210))).map Grid.toRows)
private def box23817_9_gram15_run0 : Option (Grid 12) := box23817_9_gram15_run0Rows.map Grid.ofRows
private theorem box23817_9_gram15_run0_eq : (box23817_9_gram13_right.bind (run row23817Orientation.signs 27 0xa1769162a6419231a1769162a6419231a1769162a6419231916243214261762192539153635261526052713242515321502171203210)) = box23817_9_gram15_run0 := by decide +kernel

private theorem box23817_9_gram15_run : box23817_9_gram13_right.bind (run row23817Orientation.signs 27 0xa1769162a6419231a1769162a6419231a1769162a6419231916243214261762192539153635261526052713242515321502171203210) = box23817_9_gram15_run0 :=
  box23817_9_gram15_run0_eq

private def box23817_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram15_run0 0 0 0 7 (143036190553965) false).map Grid.toRows)
private def box23817_9_gram15_left : Option (Grid 12) := box23817_9_gram15_leftRows.map Grid.ofRows
private theorem box23817_9_gram15_left_eq : splitChild? row23817Orientation.signs box23817_9_gram15_run0 0 0 0 7 (143036190553965) false = box23817_9_gram15_left := by decide +kernel

private def box23817_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram15_run0 0 0 0 7 (143036190553965) true).map Grid.toRows)
private def box23817_9_gram15_right : Option (Grid 12) := box23817_9_gram15_rightRows.map Grid.ofRows
private theorem box23817_9_gram15_right_eq : splitChild? row23817Orientation.signs box23817_9_gram15_run0 0 0 0 7 (143036190553965) true = box23817_9_gram15_right := by decide +kernel

private def box23817_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram15_left.bind (run row23817Orientation.signs 20 0x76a0a690a096a076904394a0a690a096a076a690a693a372a072a296a67192317621732176207120))).map Grid.toRows)
private def box23817_9_gram16_run0 : Option (Grid 12) := box23817_9_gram16_run0Rows.map Grid.ofRows
private theorem box23817_9_gram16_run0_eq : (box23817_9_gram15_left.bind (run row23817Orientation.signs 20 0x76a0a690a096a076904394a0a690a096a076a690a693a372a072a296a67192317621732176207120)) = box23817_9_gram16_run0 := by decide +kernel

private theorem box23817_9_gram16_run : box23817_9_gram15_left.bind (run row23817Orientation.signs 20 0x76a0a690a096a076904394a0a690a096a076a690a693a372a072a296a67192317621732176207120) = box23817_9_gram16_run0 :=
  box23817_9_gram16_run0_eq

def box23817_9_gram16 : Tree 12 := .close 20 0x76a0a690a096a076904394a0a690a096a076a690a693a372a072a296a67192317621732176207120
private theorem box23817_9_gram16_checked : box23817_9_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram16_run (by decide +kernel)

private theorem box23817_9_gram17_run : box23817_9_gram15_right.bind (run row23817Orientation.signs 0 0x0) = box23817_9_gram15_right :=
  run_from_zero row23817Orientation.signs 0 box23817_9_gram15_right

private def box23817_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram15_right 0 0 1 2 (77948422850270) false).map Grid.toRows)
private def box23817_9_gram17_left : Option (Grid 12) := box23817_9_gram17_leftRows.map Grid.ofRows
private theorem box23817_9_gram17_left_eq : splitChild? row23817Orientation.signs box23817_9_gram15_right 0 0 1 2 (77948422850270) false = box23817_9_gram17_left := by decide +kernel

private def box23817_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram15_right 0 0 1 2 (77948422850270) true).map Grid.toRows)
private def box23817_9_gram17_right : Option (Grid 12) := box23817_9_gram17_rightRows.map Grid.ofRows
private theorem box23817_9_gram17_right_eq : splitChild? row23817Orientation.signs box23817_9_gram15_right 0 0 1 2 (77948422850270) true = box23817_9_gram17_right := by decide +kernel

private def box23817_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram17_left.bind (run row23817Orientation.signs 31 0x60a7a096904394a043a0a690a396a096a0769031a690a076a693a372a0729162a671923190317621a296916263526152a671923176217321632171203210))).map Grid.toRows)
private def box23817_9_gram18_run0 : Option (Grid 12) := box23817_9_gram18_run0Rows.map Grid.ofRows
private theorem box23817_9_gram18_run0_eq : (box23817_9_gram17_left.bind (run row23817Orientation.signs 31 0x60a7a096904394a043a0a690a396a096a0769031a690a076a693a372a0729162a671923190317621a296916263526152a671923176217321632171203210)) = box23817_9_gram18_run0 := by decide +kernel

private theorem box23817_9_gram18_run : box23817_9_gram17_left.bind (run row23817Orientation.signs 31 0x60a7a096904394a043a0a690a396a096a0769031a690a076a693a372a0729162a671923190317621a296916263526152a671923176217321632171203210) = box23817_9_gram18_run0 :=
  box23817_9_gram18_run0_eq

def box23817_9_gram18 : Tree 12 := .close 31 0x60a7a096904394a043a0a690a396a096a0769031a690a076a693a372a0729162a671923190317621a296916263526152a671923176217321632171203210
private theorem box23817_9_gram18_checked : box23817_9_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram18_run (by decide +kernel)

private def box23817_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram17_right.bind (run row23817Orientation.signs 26 0xa096a076904394a043a0a690a396a096a076a693a372a6717621a396a296635261526052a6719231762173215321502171203210))).map Grid.toRows)
private def box23817_9_gram19_run0 : Option (Grid 12) := box23817_9_gram19_run0Rows.map Grid.ofRows
private theorem box23817_9_gram19_run0_eq : (box23817_9_gram17_right.bind (run row23817Orientation.signs 26 0xa096a076904394a043a0a690a396a096a076a693a372a6717621a396a296635261526052a6719231762173215321502171203210)) = box23817_9_gram19_run0 := by decide +kernel

private theorem box23817_9_gram19_run : box23817_9_gram17_right.bind (run row23817Orientation.signs 26 0xa096a076904394a043a0a690a396a096a076a693a372a6717621a396a296635261526052a6719231762173215321502171203210) = box23817_9_gram19_run0 :=
  box23817_9_gram19_run0_eq

def box23817_9_gram19 : Tree 12 := .close 26 0xa096a076904394a043a0a690a396a096a076a693a372a6717621a396a296635261526052a6719231762173215321502171203210
private theorem box23817_9_gram19_checked : box23817_9_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram19_run (by decide +kernel)

def box23817_9_gram17 : Tree 12 := .split 0 0x0 1 2 (77948422850270) box23817_9_gram18 box23817_9_gram19
private theorem box23817_9_gram17_checked : box23817_9_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram17_run box23817_9_gram17_left_eq box23817_9_gram17_right_eq box23817_9_gram18_checked box23817_9_gram19_checked

def box23817_9_gram15 : Tree 12 := .split 27 0xa1769162a6419231a1769162a6419231a1769162a6419231916243214261762192539153635261526052713242515321502171203210 0 7 (143036190553965) box23817_9_gram16 box23817_9_gram17
private theorem box23817_9_gram15_checked : box23817_9_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram15_run box23817_9_gram15_left_eq box23817_9_gram15_right_eq box23817_9_gram16_checked box23817_9_gram17_checked

def box23817_9_gram13 : Tree 12 := .split 1 0x7620 1 2 (71324576779348) box23817_9_gram14 box23817_9_gram15
private theorem box23817_9_gram13_checked : box23817_9_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram13_run box23817_9_gram13_left_eq box23817_9_gram13_right_eq box23817_9_gram14_checked box23817_9_gram15_checked

private theorem box23817_9_gram20_run : box23817_9_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_9_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_9_gram12_right

private def box23817_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram12_right 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23817_9_gram20_left : Option (Grid 12) := box23817_9_gram20_leftRows.map Grid.ofRows
private theorem box23817_9_gram20_left_eq : splitChild? row23817Orientation.signs box23817_9_gram12_right 0 0 1 2 (71324576779348) false = box23817_9_gram20_left := by decide +kernel

private def box23817_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram12_right 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23817_9_gram20_right : Option (Grid 12) := box23817_9_gram20_rightRows.map Grid.ofRows
private theorem box23817_9_gram20_right_eq : splitChild? row23817Orientation.signs box23817_9_gram12_right 0 0 1 2 (71324576779348) true = box23817_9_gram20_right := by decide +kernel

private def box23817_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram20_left.bind (run row23817Orientation.signs 32 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a641923176215021716021607620a176a07691626052a64192317621b32153215021716021607620a17691639153635260523251a641762153215021b1609160712061204210))).map Grid.toRows)
private def box23817_9_gram21_run0 : Option (Grid 12) := box23817_9_gram21_run0Rows.map Grid.ofRows
private theorem box23817_9_gram21_run0_eq : (box23817_9_gram20_left.bind (run row23817Orientation.signs 32 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a641923176215021716021607620a176a07691626052a64192317621b32153215021716021607620a17691639153635260523251a641762153215021b1609160712061204210)) = box23817_9_gram21_run0 := by decide +kernel

private def box23817_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram21_run0.bind (run row23817Orientation.signs 32 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a64192317621))).map Grid.toRows)
private def box23817_9_gram21_run32 : Option (Grid 12) := box23817_9_gram21_run32Rows.map Grid.ofRows
private theorem box23817_9_gram21_run32_eq : (box23817_9_gram21_run0.bind (run row23817Orientation.signs 32 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a64192317621)) = box23817_9_gram21_run32 := by decide +kernel

private def box23817_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram21_run32.bind (run row23817Orientation.signs 32 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a06140619231))).map Grid.toRows)
private def box23817_9_gram21_run64 : Option (Grid 12) := box23817_9_gram21_run64Rows.map Grid.ofRows
private theorem box23817_9_gram21_run64_eq : (box23817_9_gram21_run32.bind (run row23817Orientation.signs 32 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a06140619231)) = box23817_9_gram21_run64 := by decide +kernel

private def box23817_9_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram21_run64.bind (run row23817Orientation.signs 31 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b261))).map Grid.toRows)
private def box23817_9_gram21_run96 : Option (Grid 12) := box23817_9_gram21_run96Rows.map Grid.ofRows
private theorem box23817_9_gram21_run96_eq : (box23817_9_gram21_run64.bind (run row23817Orientation.signs 31 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b261)) = box23817_9_gram21_run96 := by decide +kernel

private theorem box23817_9_gram21_run : box23817_9_gram20_left.bind (run row23817Orientation.signs 127 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a641923176215021716021607620a176a07691626052a64192317621b32153215021716021607620a17691639153635260523251a641762153215021b1609160712061204210) = box23817_9_gram21_run96 :=
  run_from_eq row23817Orientation.signs 32 95 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a641923176215021716021607620a176a07691626052a64192317621b32153215021716021607620a17691639153635260523251a641762153215021b1609160712061204210 box23817_9_gram21_run0_eq (run_from_eq row23817Orientation.signs 32 63 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a64192317621 box23817_9_gram21_run32_eq (run_from_eq row23817Orientation.signs 32 31 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a06140619231 box23817_9_gram21_run64_eq (box23817_9_gram21_run96_eq)))

def box23817_9_gram21 : Tree 12 := .close 127 0x70b8b7a8a8b680b6ba86a876a895a87598b486b48594b0946493b083b963986394539543904384b2b3829562b3428532843286b186718271b7615461b26142614061a5414321b9a094a064a0a6907160ba40a6406310a176a0769043b142546143614261a0614061432164b094a064a0a690a176a076b061a061406192319031a690a176a07691626052b1329231903176215021a6907160216076206310b382a07291626052a24192319031a276a1769162803282714261a641923176215021716021607620a176a07691626052a64192317621b32153215021716021607620a17691639153635260523251a641762153215021b1609160712061204210
private theorem box23817_9_gram21_checked : box23817_9_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram21_run (by decide +kernel)

private def box23817_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram20_right.bind (run row23817Orientation.signs 6 0x916254619253615253213210))).map Grid.toRows)
private def box23817_9_gram22_run0 : Option (Grid 12) := box23817_9_gram22_run0Rows.map Grid.ofRows
private theorem box23817_9_gram22_run0_eq : (box23817_9_gram20_right.bind (run row23817Orientation.signs 6 0x916254619253615253213210)) = box23817_9_gram22_run0 := by decide +kernel

private theorem box23817_9_gram22_run : box23817_9_gram20_right.bind (run row23817Orientation.signs 6 0x916254619253615253213210) = box23817_9_gram22_run0 :=
  box23817_9_gram22_run0_eq

private def box23817_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram22_run0 0 0 0 7 (161449348169358) false).map Grid.toRows)
private def box23817_9_gram22_left : Option (Grid 12) := box23817_9_gram22_leftRows.map Grid.ofRows
private theorem box23817_9_gram22_left_eq : splitChild? row23817Orientation.signs box23817_9_gram22_run0 0 0 0 7 (161449348169358) false = box23817_9_gram22_left := by decide +kernel

private def box23817_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram22_run0 0 0 0 7 (161449348169358) true).map Grid.toRows)
private def box23817_9_gram22_right : Option (Grid 12) := box23817_9_gram22_rightRows.map Grid.ofRows
private theorem box23817_9_gram22_right_eq : splitChild? row23817Orientation.signs box23817_9_gram22_run0 0 0 0 7 (161449348169358) true = box23817_9_gram22_right := by decide +kernel

private def box23817_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram22_left.bind (run row23817Orientation.signs 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120))).map Grid.toRows)
private def box23817_9_gram23_run0 : Option (Grid 12) := box23817_9_gram23_run0Rows.map Grid.ofRows
private theorem box23817_9_gram23_run0_eq : (box23817_9_gram22_left.bind (run row23817Orientation.signs 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120)) = box23817_9_gram23_run0 := by decide +kernel

private theorem box23817_9_gram23_run : box23817_9_gram22_left.bind (run row23817Orientation.signs 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120) = box23817_9_gram23_run0 :=
  box23817_9_gram23_run0_eq

private def box23817_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram23_run0 0 0 1 2 (77948422850270) false).map Grid.toRows)
private def box23817_9_gram23_left : Option (Grid 12) := box23817_9_gram23_leftRows.map Grid.ofRows
private theorem box23817_9_gram23_left_eq : splitChild? row23817Orientation.signs box23817_9_gram23_run0 0 0 1 2 (77948422850270) false = box23817_9_gram23_left := by decide +kernel

private def box23817_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram23_run0 0 0 1 2 (77948422850270) true).map Grid.toRows)
private def box23817_9_gram23_right : Option (Grid 12) := box23817_9_gram23_rightRows.map Grid.ofRows
private theorem box23817_9_gram23_right_eq : splitChild? row23817Orientation.signs box23817_9_gram23_run0 0 0 1 2 (77948422850270) true = box23817_9_gram23_right := by decide +kernel

private def box23817_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram23_left.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031a690a0729162a2419231903154214321a176916242614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210))).map Grid.toRows)
private def box23817_9_gram24_run0 : Option (Grid 12) := box23817_9_gram24_run0Rows.map Grid.ofRows
private theorem box23817_9_gram24_run0_eq : (box23817_9_gram23_left.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031a690a0729162a2419231903154214321a176916242614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210)) = box23817_9_gram24_run0 := by decide +kernel

private def box23817_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram24_run0.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031))).map Grid.toRows)
private def box23817_9_gram24_run32 : Option (Grid 12) := box23817_9_gram24_run32Rows.map Grid.ofRows
private theorem box23817_9_gram24_run32_eq : (box23817_9_gram24_run0.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031)) = box23817_9_gram24_run32 := by decide +kernel

private def box23817_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram24_run32.bind (run row23817Orientation.signs 16 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b4))).map Grid.toRows)
private def box23817_9_gram24_run64 : Option (Grid 12) := box23817_9_gram24_run64Rows.map Grid.ofRows
private theorem box23817_9_gram24_run64_eq : (box23817_9_gram24_run32.bind (run row23817Orientation.signs 16 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b4)) = box23817_9_gram24_run64 := by decide +kernel

private theorem box23817_9_gram24_run : box23817_9_gram23_left.bind (run row23817Orientation.signs 80 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031a690a0729162a2419231903154214321a176916242614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210) = box23817_9_gram24_run64 :=
  run_from_eq row23817Orientation.signs 32 48 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031a690a0729162a2419231903154214321a176916242614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210 box23817_9_gram24_run0_eq (run_from_eq row23817Orientation.signs 32 16 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031 box23817_9_gram24_run32_eq (box23817_9_gram24_run64_eq))

def box23817_9_gram24 : Tree 12 := .close 80 0x104343b2b38282b1b281b26142614061432164a0a690b18781b6a076a67586b464939043b142843286718271b7614261a0614061a541432194a064a0a690a640a576a176a076a6759043b1424261a0614061a54194a064a0a690a176a0769031a690a0729162a2419231903154214321a176916242614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210
private theorem box23817_9_gram24_checked : box23817_9_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram24_run (by decide +kernel)

private def box23817_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram23_right.bind (run row23817Orientation.signs 32 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a0614061923194a064a0a690a176a07690314321a690a07691628271a0714261a64192319031762164216321a176916263526152605242514051923176215321502171203210))).map Grid.toRows)
private def box23817_9_gram25_run0 : Option (Grid 12) := box23817_9_gram25_run0Rows.map Grid.ofRows
private theorem box23817_9_gram25_run0_eq : (box23817_9_gram23_right.bind (run row23817Orientation.signs 32 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a0614061923194a064a0a690a176a07690314321a690a07691628271a0714261a64192319031762164216321a176916263526152605242514051923176215321502171203210)) = box23817_9_gram25_run0 := by decide +kernel

private def box23817_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram25_run0.bind (run row23817Orientation.signs 19 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a06140619231))).map Grid.toRows)
private def box23817_9_gram25_run32 : Option (Grid 12) := box23817_9_gram25_run32Rows.map Grid.ofRows
private theorem box23817_9_gram25_run32_eq : (box23817_9_gram25_run0.bind (run row23817Orientation.signs 19 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a06140619231)) = box23817_9_gram25_run32 := by decide +kernel

private theorem box23817_9_gram25_run : box23817_9_gram23_right.bind (run row23817Orientation.signs 51 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a0614061923194a064a0a690a176a07690314321a690a07691628271a0714261a64192319031762164216321a176916263526152605242514051923176215321502171203210) = box23817_9_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 19 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a0614061923194a064a0a690a176a07690314321a690a07691628271a0714261a64192319031762164216321a176916263526152605242514051923176215321502171203210 box23817_9_gram25_run0_eq (box23817_9_gram25_run32_eq)

def box23817_9_gram25 : Tree 12 := .close 51 0x21b8b296b1646493b9639243b942b3424361426194a064a0a690a0769043a671a0614061923194a064a0a690a176a07690314321a690a07691628271a0714261a64192319031762164216321a176916263526152605242514051923176215321502171203210
private theorem box23817_9_gram25_checked : box23817_9_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram25_run (by decide +kernel)

def box23817_9_gram23 : Tree 12 := .split 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120 1 2 (77948422850270) box23817_9_gram24 box23817_9_gram25
private theorem box23817_9_gram23_checked : box23817_9_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram23_run box23817_9_gram23_left_eq box23817_9_gram23_right_eq box23817_9_gram24_checked box23817_9_gram25_checked

private def box23817_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram22_right.bind (run row23817Orientation.signs 2 0x91629231))).map Grid.toRows)
private def box23817_9_gram26_run0 : Option (Grid 12) := box23817_9_gram26_run0Rows.map Grid.ofRows
private theorem box23817_9_gram26_run0_eq : (box23817_9_gram22_right.bind (run row23817Orientation.signs 2 0x91629231)) = box23817_9_gram26_run0 := by decide +kernel

private theorem box23817_9_gram26_run : box23817_9_gram22_right.bind (run row23817Orientation.signs 2 0x91629231) = box23817_9_gram26_run0 :=
  box23817_9_gram26_run0_eq

private def box23817_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram26_run0 0 0 1 2 (77948422850270) false).map Grid.toRows)
private def box23817_9_gram26_left : Option (Grid 12) := box23817_9_gram26_leftRows.map Grid.ofRows
private theorem box23817_9_gram26_left_eq : splitChild? row23817Orientation.signs box23817_9_gram26_run0 0 0 1 2 (77948422850270) false = box23817_9_gram26_left := by decide +kernel

private def box23817_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram26_run0 0 0 1 2 (77948422850270) true).map Grid.toRows)
private def box23817_9_gram26_right : Option (Grid 12) := box23817_9_gram26_rightRows.map Grid.ofRows
private theorem box23817_9_gram26_right_eq : splitChild? row23817Orientation.signs box23817_9_gram26_run0 0 0 1 2 (77948422850270) true = box23817_9_gram26_right := by decide +kernel

private def box23817_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram26_left.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b13281328271a64192314321a276a176b3829162813282714261a64192317621b3216321a176b1629162635261526052813282714251a64192317621502171203210))).map Grid.toRows)
private def box23817_9_gram27_run0 : Option (Grid 12) := box23817_9_gram27_run0Rows.map Grid.ofRows
private theorem box23817_9_gram27_run0_eq : (box23817_9_gram26_left.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b13281328271a64192314321a276a176b3829162813282714261a64192317621b3216321a176b1629162635261526052813282714251a64192317621502171203210)) = box23817_9_gram27_run0 := by decide +kernel

private def box23817_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram27_run0.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b132))).map Grid.toRows)
private def box23817_9_gram27_run32 : Option (Grid 12) := box23817_9_gram27_run32Rows.map Grid.ofRows
private theorem box23817_9_gram27_run32_eq : (box23817_9_gram27_run0.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b132)) = box23817_9_gram27_run32 := by decide +kernel

private def box23817_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram27_run32.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963))).map Grid.toRows)
private def box23817_9_gram27_run64 : Option (Grid 12) := box23817_9_gram27_run64Rows.map Grid.ofRows
private theorem box23817_9_gram27_run64_eq : (box23817_9_gram27_run32.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963)) = box23817_9_gram27_run64 := by decide +kernel

private def box23817_9_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram27_run64.bind (run row23817Orientation.signs 1 0x1043))).map Grid.toRows)
private def box23817_9_gram27_run96 : Option (Grid 12) := box23817_9_gram27_run96Rows.map Grid.ofRows
private theorem box23817_9_gram27_run96_eq : (box23817_9_gram27_run64.bind (run row23817Orientation.signs 1 0x1043)) = box23817_9_gram27_run96 := by decide +kernel

private theorem box23817_9_gram27_run : box23817_9_gram26_left.bind (run row23817Orientation.signs 97 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b13281328271a64192314321a276a176b3829162813282714261a64192317621b3216321a176b1629162635261526052813282714251a64192317621502171203210) = box23817_9_gram27_run96 :=
  run_from_eq row23817Orientation.signs 32 65 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b13281328271a64192314321a276a176b3829162813282714261a64192317621b3216321a176b1629162635261526052813282714251a64192317621502171203210 box23817_9_gram27_run0_eq (run_from_eq row23817Orientation.signs 32 33 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b132 box23817_9_gram27_run32_eq (run_from_eq row23817Orientation.signs 32 1 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963 box23817_9_gram27_run64_eq (box23817_9_gram27_run96_eq)))

def box23817_9_gram27 : Tree 12 := .close 97 0x104343b2b38282b1b2818271b26142614061432164a0a69081b6a076b1a49043b1328132867143614261a0614061a64164b094a064a0ba90a690ba40a176a076b963b3828271b261b0619031b321a690a0769162b13281328271b26192319031a690b960a076b382a0729162b13281328271b261a24192319031a176b3829162b13281328271a64192314321a276a176b3829162813282714261a64192317621b3216321a176b1629162635261526052813282714251a64192317621502171203210
private theorem box23817_9_gram27_checked : box23817_9_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box23817_9_gram27_run (by decide +kernel)

private def box23817_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram26_right.bind (run row23817Orientation.signs 32 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a07691628132827192319031a690a076916281328271a64192319031a176a07291624061a641923176216421a276a176916263526152605242514051a641923176215321502171203210))).map Grid.toRows)
private def box23817_9_gram28_run0 : Option (Grid 12) := box23817_9_gram28_run0Rows.map Grid.ofRows
private theorem box23817_9_gram28_run0_eq : (box23817_9_gram26_right.bind (run row23817Orientation.signs 32 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a07691628132827192319031a690a076916281328271a64192319031a176a07291624061a641923176216421a276a176916263526152605242514051a641923176215321502171203210)) = box23817_9_gram28_run0 := by decide +kernel

private def box23817_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram28_run0.bind (run row23817Orientation.signs 32 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a0769162813282719231))).map Grid.toRows)
private def box23817_9_gram28_run32 : Option (Grid 12) := box23817_9_gram28_run32Rows.map Grid.ofRows
private theorem box23817_9_gram28_run32_eq : (box23817_9_gram28_run0.bind (run row23817Orientation.signs 32 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a0769162813282719231)) = box23817_9_gram28_run32 := by decide +kernel

private def box23817_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_gram28_run32.bind (run row23817Orientation.signs 2 0xba90b960))).map Grid.toRows)
private def box23817_9_gram28_run64 : Option (Grid 12) := box23817_9_gram28_run64Rows.map Grid.ofRows
private theorem box23817_9_gram28_run64_eq : (box23817_9_gram28_run32.bind (run row23817Orientation.signs 2 0xba90b960)) = box23817_9_gram28_run64 := by decide +kernel

private theorem box23817_9_gram28_run : box23817_9_gram26_right.bind (run row23817Orientation.signs 66 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a07691628132827192319031a690a076916281328271a64192319031a176a07291624061a641923176216421a276a176916263526152605242514051a641923176215321502171203210) = box23817_9_gram28_run64 :=
  run_from_eq row23817Orientation.signs 32 34 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a07691628132827192319031a690a076916281328271a64192319031a176a07291624061a641923176216421a276a176916263526152605242514051a641923176215321502171203210 box23817_9_gram28_run0_eq (run_from_eq row23817Orientation.signs 32 2 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a0769162813282719231 box23817_9_gram28_run32_eq (box23817_9_gram28_run64_eq))

def box23817_9_gram28 : Tree 12 := .close 66 0xba90b960ba40b940a076b094b083b96394539043b3829562b342803282714261a061432194a064a0a690a640a176a07642614061903164a0a690a07691628132827192319031a690a076916281328271a64192319031a176a07291624061a641923176216421a276a176916263526152605242514051a641923176215321502171203210
private theorem box23817_9_gram28_checked : box23817_9_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box23817_9_gram28_run (by decide +kernel)

def box23817_9_gram26 : Tree 12 := .split 2 0x91629231 1 2 (77948422850270) box23817_9_gram27 box23817_9_gram28
private theorem box23817_9_gram26_checked : box23817_9_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram26_run box23817_9_gram26_left_eq box23817_9_gram26_right_eq box23817_9_gram27_checked box23817_9_gram28_checked

def box23817_9_gram22 : Tree 12 := .split 6 0x916254619253615253213210 0 7 (161449348169358) box23817_9_gram23 box23817_9_gram26
private theorem box23817_9_gram22_checked : box23817_9_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram22_run box23817_9_gram22_left_eq box23817_9_gram22_right_eq box23817_9_gram23_checked box23817_9_gram26_checked

def box23817_9_gram20 : Tree 12 := .split 0 0x0 1 2 (71324576779348) box23817_9_gram21 box23817_9_gram22
private theorem box23817_9_gram20_checked : box23817_9_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_9_gram20_run box23817_9_gram20_left_eq box23817_9_gram20_right_eq box23817_9_gram21_checked box23817_9_gram22_checked

def box23817_9_gram12 : Tree 12 := .split 4 0x2160605250212160 0 7 (152242769361662) box23817_9_gram13 box23817_9_gram20
theorem box23817_9_gram12_checked : box23817_9_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_9_gram12_run box23817_9_gram12_left_eq box23817_9_gram12_right_eq box23817_9_gram13_checked box23817_9_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
