module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

/-! # Gram checks for row 23817 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram11_left.bind (run row23817Orientation.signs 5 0x60525021216060525021))).map Grid.toRows)
private def box23817_8_gram12_run0 : Option (Grid 12) := box23817_8_gram12_run0Rows.map Grid.ofRows
private theorem box23817_8_gram12_run0_eq : (box23817_8_gram11_left.bind (run row23817Orientation.signs 5 0x60525021216060525021)) = box23817_8_gram12_run0 := by decide +kernel

private theorem box23817_8_gram12_run : box23817_8_gram11_left.bind (run row23817Orientation.signs 5 0x60525021216060525021) = box23817_8_gram12_run0 :=
  box23817_8_gram12_run0_eq

private def box23817_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram12_run0 0 0 0 7 (151663292305666) false).map Grid.toRows)
private def box23817_8_gram12_left : Option (Grid 12) := box23817_8_gram12_leftRows.map Grid.ofRows
private theorem box23817_8_gram12_left_eq : splitChild? row23817Orientation.signs box23817_8_gram12_run0 0 0 0 7 (151663292305666) false = box23817_8_gram12_left := by decide +kernel

private def box23817_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram12_run0 0 0 0 7 (151663292305666) true).map Grid.toRows)
private def box23817_8_gram12_right : Option (Grid 12) := box23817_8_gram12_rightRows.map Grid.ofRows
private theorem box23817_8_gram12_right_eq : splitChild? row23817Orientation.signs box23817_8_gram12_run0 0 0 0 7 (151663292305666) true = box23817_8_gram12_right := by decide +kernel

private def box23817_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram12_left.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_8_gram13_run0 : Option (Grid 12) := box23817_8_gram13_run0Rows.map Grid.ofRows
private theorem box23817_8_gram13_run0_eq : (box23817_8_gram12_left.bind (run row23817Orientation.signs 1 0x7620)) = box23817_8_gram13_run0 := by decide +kernel

private theorem box23817_8_gram13_run : box23817_8_gram12_left.bind (run row23817Orientation.signs 1 0x7620) = box23817_8_gram13_run0 :=
  box23817_8_gram13_run0_eq

private def box23817_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram13_run0 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23817_8_gram13_left : Option (Grid 12) := box23817_8_gram13_leftRows.map Grid.ofRows
private theorem box23817_8_gram13_left_eq : splitChild? row23817Orientation.signs box23817_8_gram13_run0 0 0 1 2 (70422247599544) false = box23817_8_gram13_left := by decide +kernel

private def box23817_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram13_run0 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23817_8_gram13_right : Option (Grid 12) := box23817_8_gram13_rightRows.map Grid.ofRows
private theorem box23817_8_gram13_right_eq : splitChild? row23817Orientation.signs box23817_8_gram13_run0 0 0 1 2 (70422247599544) true = box23817_8_gram13_right := by decide +kernel

private def box23817_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram13_left.bind (run row23817Orientation.signs 32 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a671903176216421432150217160216076206310a396a29691626052a67142614061a64192317621502171602160762073206310a17691639153635260523251a64176215321502191602160712061204210))).map Grid.toRows)
private def box23817_8_gram14_run0 : Option (Grid 12) := box23817_8_gram14_run0Rows.map Grid.ofRows
private theorem box23817_8_gram14_run0_eq : (box23817_8_gram13_left.bind (run row23817Orientation.signs 32 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a671903176216421432150217160216076206310a396a29691626052a67142614061a64192317621502171602160762073206310a17691639153635260523251a64176215321502191602160712061204210)) = box23817_8_gram14_run0 := by decide +kernel

private def box23817_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram14_run0.bind (run row23817Orientation.signs 27 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a67190317621642143215021716021607620))).map Grid.toRows)
private def box23817_8_gram14_run32 : Option (Grid 12) := box23817_8_gram14_run32Rows.map Grid.ofRows
private theorem box23817_8_gram14_run32_eq : (box23817_8_gram14_run0.bind (run row23817Orientation.signs 27 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a67190317621642143215021716021607620)) = box23817_8_gram14_run32 := by decide +kernel

private theorem box23817_8_gram14_run : box23817_8_gram13_left.bind (run row23817Orientation.signs 59 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a671903176216421432150217160216076206310a396a29691626052a67142614061a64192317621502171602160762073206310a17691639153635260523251a64176215321502191602160712061204210) = box23817_8_gram14_run32 :=
  run_from_eq row23817Orientation.signs 32 27 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a671903176216421432150217160216076206310a396a29691626052a67142614061a64192317621502171602160762073206310a17691639153635260523251a64176215321502191602160712061204210 box23817_8_gram14_run0_eq (box23817_8_gram14_run32_eq)

def box23817_8_gram14 : Tree 12 := .close 59 0x76a0a690a096a0769043a671436194a064a0a69071607620a096a076a693a372a0726052a671903176216421432150217160216076206310a396a29691626052a67142614061a64192317621502171602160762073206310a17691639153635260523251a64176215321502191602160712061204210
private theorem box23817_8_gram14_checked : box23817_8_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram14_run (by decide +kernel)

private def box23817_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram13_right.bind (run row23817Orientation.signs 21 0xa1769162a641923143219162546142614251762176209253915363526152605271325321502171203210))).map Grid.toRows)
private def box23817_8_gram15_run0 : Option (Grid 12) := box23817_8_gram15_run0Rows.map Grid.ofRows
private theorem box23817_8_gram15_run0_eq : (box23817_8_gram13_right.bind (run row23817Orientation.signs 21 0xa1769162a641923143219162546142614251762176209253915363526152605271325321502171203210)) = box23817_8_gram15_run0 := by decide +kernel

private theorem box23817_8_gram15_run : box23817_8_gram13_right.bind (run row23817Orientation.signs 21 0xa1769162a641923143219162546142614251762176209253915363526152605271325321502171203210) = box23817_8_gram15_run0 :=
  box23817_8_gram15_run0_eq

private def box23817_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram15_run0 0 0 0 7 (142421706639792) false).map Grid.toRows)
private def box23817_8_gram15_left : Option (Grid 12) := box23817_8_gram15_leftRows.map Grid.ofRows
private theorem box23817_8_gram15_left_eq : splitChild? row23817Orientation.signs box23817_8_gram15_run0 0 0 0 7 (142421706639792) false = box23817_8_gram15_left := by decide +kernel

private def box23817_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram15_run0 0 0 0 7 (142421706639792) true).map Grid.toRows)
private def box23817_8_gram15_right : Option (Grid 12) := box23817_8_gram15_rightRows.map Grid.ofRows
private theorem box23817_8_gram15_right_eq : splitChild? row23817Orientation.signs box23817_8_gram15_run0 0 0 0 7 (142421706639792) true = box23817_8_gram15_right := by decide +kernel

private def box23817_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram15_left.bind (run row23817Orientation.signs 25 0x60a990a7a096a07697a59043a54194a0a690a096a176a076a693a372a072a396a29697537532a67192317621732176207120))).map Grid.toRows)
private def box23817_8_gram16_run0 : Option (Grid 12) := box23817_8_gram16_run0Rows.map Grid.ofRows
private theorem box23817_8_gram16_run0_eq : (box23817_8_gram15_left.bind (run row23817Orientation.signs 25 0x60a990a7a096a07697a59043a54194a0a690a096a176a076a693a372a072a396a29697537532a67192317621732176207120)) = box23817_8_gram16_run0 := by decide +kernel

private theorem box23817_8_gram16_run : box23817_8_gram15_left.bind (run row23817Orientation.signs 25 0x60a990a7a096a07697a59043a54194a0a690a096a176a076a693a372a072a396a29697537532a67192317621732176207120) = box23817_8_gram16_run0 :=
  box23817_8_gram16_run0_eq

def box23817_8_gram16 : Tree 12 := .close 25 0x60a990a7a096a07697a59043a54194a0a690a096a176a076a693a372a072a396a29697537532a67192317621732176207120
private theorem box23817_8_gram16_checked : box23817_8_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram16_run (by decide +kernel)

private theorem box23817_8_gram17_run : box23817_8_gram15_right.bind (run row23817Orientation.signs 0 0x0) = box23817_8_gram15_right :=
  run_from_zero row23817Orientation.signs 0 box23817_8_gram15_right

private def box23817_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram15_right 0 0 1 2 (77096188657467) false).map Grid.toRows)
private def box23817_8_gram17_left : Option (Grid 12) := box23817_8_gram17_leftRows.map Grid.ofRows
private theorem box23817_8_gram17_left_eq : splitChild? row23817Orientation.signs box23817_8_gram15_right 0 0 1 2 (77096188657467) false = box23817_8_gram17_left := by decide +kernel

private def box23817_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram15_right 0 0 1 2 (77096188657467) true).map Grid.toRows)
private def box23817_8_gram17_right : Option (Grid 12) := box23817_8_gram17_rightRows.map Grid.ofRows
private theorem box23817_8_gram17_right_eq : splitChild? row23817Orientation.signs box23817_8_gram15_right 0 0 1 2 (77096188657467) true = box23817_8_gram17_right := by decide +kernel

private def box23817_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram17_left.bind (run row23817Orientation.signs 32 0xa096a076a6939043a372436194a064a0a690a396a296a096a276a076a693a372a671923176216421a396a296916263526152a67142519231762173216321602171203210))).map Grid.toRows)
private def box23817_8_gram18_run0 : Option (Grid 12) := box23817_8_gram18_run0Rows.map Grid.ofRows
private theorem box23817_8_gram18_run0_eq : (box23817_8_gram17_left.bind (run row23817Orientation.signs 32 0xa096a076a6939043a372436194a064a0a690a396a296a096a276a076a693a372a671923176216421a396a296916263526152a67142519231762173216321602171203210)) = box23817_8_gram18_run0 := by decide +kernel

private def box23817_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram18_run0.bind (run row23817Orientation.signs 2 0xa096a076))).map Grid.toRows)
private def box23817_8_gram18_run32 : Option (Grid 12) := box23817_8_gram18_run32Rows.map Grid.ofRows
private theorem box23817_8_gram18_run32_eq : (box23817_8_gram18_run0.bind (run row23817Orientation.signs 2 0xa096a076)) = box23817_8_gram18_run32 := by decide +kernel

private theorem box23817_8_gram18_run : box23817_8_gram17_left.bind (run row23817Orientation.signs 34 0xa096a076a6939043a372436194a064a0a690a396a296a096a276a076a693a372a671923176216421a396a296916263526152a67142519231762173216321602171203210) = box23817_8_gram18_run32 :=
  run_from_eq row23817Orientation.signs 32 2 0xa096a076a6939043a372436194a064a0a690a396a296a096a276a076a693a372a671923176216421a396a296916263526152a67142519231762173216321602171203210 box23817_8_gram18_run0_eq (box23817_8_gram18_run32_eq)

def box23817_8_gram18 : Tree 12 := .close 34 0xa096a076a6939043a372436194a064a0a690a396a296a096a276a076a693a372a671923176216421a396a296916263526152a67142519231762173216321602171203210
private theorem box23817_8_gram18_checked : box23817_8_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram18_run (by decide +kernel)

private def box23817_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram17_right.bind (run row23817Orientation.signs 17 0x32a7a396a296a693a372a671a396a29663526152a671923176217321532171203210))).map Grid.toRows)
private def box23817_8_gram19_run0 : Option (Grid 12) := box23817_8_gram19_run0Rows.map Grid.ofRows
private theorem box23817_8_gram19_run0_eq : (box23817_8_gram17_right.bind (run row23817Orientation.signs 17 0x32a7a396a296a693a372a671a396a29663526152a671923176217321532171203210)) = box23817_8_gram19_run0 := by decide +kernel

private theorem box23817_8_gram19_run : box23817_8_gram17_right.bind (run row23817Orientation.signs 17 0x32a7a396a296a693a372a671a396a29663526152a671923176217321532171203210) = box23817_8_gram19_run0 :=
  box23817_8_gram19_run0_eq

def box23817_8_gram19 : Tree 12 := .close 17 0x32a7a396a296a693a372a671a396a29663526152a671923176217321532171203210
private theorem box23817_8_gram19_checked : box23817_8_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram19_run (by decide +kernel)

def box23817_8_gram17 : Tree 12 := .split 0 0x0 1 2 (77096188657467) box23817_8_gram18 box23817_8_gram19
private theorem box23817_8_gram17_checked : box23817_8_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram17_run box23817_8_gram17_left_eq box23817_8_gram17_right_eq box23817_8_gram18_checked box23817_8_gram19_checked

def box23817_8_gram15 : Tree 12 := .split 21 0xa1769162a641923143219162546142614251762176209253915363526152605271325321502171203210 0 7 (142421706639792) box23817_8_gram16 box23817_8_gram17
private theorem box23817_8_gram15_checked : box23817_8_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram15_run box23817_8_gram15_left_eq box23817_8_gram15_right_eq box23817_8_gram16_checked box23817_8_gram17_checked

def box23817_8_gram13 : Tree 12 := .split 1 0x7620 1 2 (70422247599544) box23817_8_gram14 box23817_8_gram15
private theorem box23817_8_gram13_checked : box23817_8_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram13_run box23817_8_gram13_left_eq box23817_8_gram13_right_eq box23817_8_gram14_checked box23817_8_gram15_checked

private theorem box23817_8_gram20_run : box23817_8_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_8_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_8_gram12_right

private def box23817_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram12_right 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23817_8_gram20_left : Option (Grid 12) := box23817_8_gram20_leftRows.map Grid.ofRows
private theorem box23817_8_gram20_left_eq : splitChild? row23817Orientation.signs box23817_8_gram12_right 0 0 1 2 (70422247599544) false = box23817_8_gram20_left := by decide +kernel

private def box23817_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram12_right 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23817_8_gram20_right : Option (Grid 12) := box23817_8_gram20_rightRows.map Grid.ofRows
private theorem box23817_8_gram20_right_eq : splitChild? row23817Orientation.signs box23817_8_gram12_right 0 0 1 2 (70422247599544) true = box23817_8_gram20_right := by decide +kernel

private def box23817_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram20_left.bind (run row23817Orientation.signs 32 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162605242614061a641923176215021716021607620a1769162605292317621b321502171602160762091639153635260523251a641532150219160216061204210))).map Grid.toRows)
private def box23817_8_gram21_run0 : Option (Grid 12) := box23817_8_gram21_run0Rows.map Grid.ofRows
private theorem box23817_8_gram21_run0_eq : (box23817_8_gram20_left.bind (run row23817Orientation.signs 32 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162605242614061a641923176215021716021607620a1769162605292317621b321502171602160762091639153635260523251a641532150219160216061204210)) = box23817_8_gram21_run0 := by decide +kernel

private def box23817_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram21_run0.bind (run row23817Orientation.signs 32 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162))).map Grid.toRows)
private def box23817_8_gram21_run32 : Option (Grid 12) := box23817_8_gram21_run32Rows.map Grid.ofRows
private theorem box23817_8_gram21_run32_eq : (box23817_8_gram21_run0.bind (run row23817Orientation.signs 32 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162)) = box23817_8_gram21_run32 := by decide +kernel

private def box23817_8_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram21_run32.bind (run row23817Orientation.signs 32 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a0614061))).map Grid.toRows)
private def box23817_8_gram21_run64 : Option (Grid 12) := box23817_8_gram21_run64Rows.map Grid.ofRows
private theorem box23817_8_gram21_run64_eq : (box23817_8_gram21_run32.bind (run row23817Orientation.signs 32 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a0614061)) = box23817_8_gram21_run64 := by decide +kernel

private def box23817_8_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram21_run64.bind (run row23817Orientation.signs 4 0xb182b142813282b1))).map Grid.toRows)
private def box23817_8_gram21_run96 : Option (Grid 12) := box23817_8_gram21_run96Rows.map Grid.ofRows
private theorem box23817_8_gram21_run96_eq : (box23817_8_gram21_run64.bind (run row23817Orientation.signs 4 0xb182b142813282b1)) = box23817_8_gram21_run96 := by decide +kernel

private theorem box23817_8_gram21_run : box23817_8_gram20_left.bind (run row23817Orientation.signs 100 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162605242614061a641923176215021716021607620a1769162605292317621b321502171602160762091639153635260523251a641532150219160216061204210) = box23817_8_gram21_run96 :=
  run_from_eq row23817Orientation.signs 32 68 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162605242614061a641923176215021716021607620a1769162605292317621b321502171602160762091639153635260523251a641532150219160216061204210 box23817_8_gram21_run0_eq (run_from_eq row23817Orientation.signs 32 36 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162 box23817_8_gram21_run32_eq (run_from_eq row23817Orientation.signs 32 4 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a0614061 box23817_8_gram21_run64_eq (box23817_8_gram21_run96_eq)))

def box23817_8_gram21 : Tree 12 := .close 100 0xb182b142813282b1b2818271b261426164a0a69081b6a076b16464939453904395624361a0614061a641923164b094a064a0a6905310a176a0768132867182715461b061a061406164a0a690b16071602160a176a0766052b1329031762143215021a6907160b382a072916281328271a2419231903176217160216076206310a276a176a0769162605242614061a641923176215021716021607620a1769162605292317621b321502171602160762091639153635260523251a641532150219160216061204210
private theorem box23817_8_gram21_checked : box23817_8_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram21_run (by decide +kernel)

private def box23817_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram20_right.bind (run row23817Orientation.signs 7 0x9162546192539153615253213210))).map Grid.toRows)
private def box23817_8_gram22_run0 : Option (Grid 12) := box23817_8_gram22_run0Rows.map Grid.ofRows
private theorem box23817_8_gram22_run0_eq : (box23817_8_gram20_right.bind (run row23817Orientation.signs 7 0x9162546192539153615253213210)) = box23817_8_gram22_run0 := by decide +kernel

private theorem box23817_8_gram22_run : box23817_8_gram20_right.bind (run row23817Orientation.signs 7 0x9162546192539153615253213210) = box23817_8_gram22_run0 :=
  box23817_8_gram22_run0_eq

private def box23817_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram22_run0 0 0 0 7 (160904877971539) false).map Grid.toRows)
private def box23817_8_gram22_left : Option (Grid 12) := box23817_8_gram22_leftRows.map Grid.ofRows
private theorem box23817_8_gram22_left_eq : splitChild? row23817Orientation.signs box23817_8_gram22_run0 0 0 0 7 (160904877971539) false = box23817_8_gram22_left := by decide +kernel

private def box23817_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram22_run0 0 0 0 7 (160904877971539) true).map Grid.toRows)
private def box23817_8_gram22_right : Option (Grid 12) := box23817_8_gram22_rightRows.map Grid.ofRows
private theorem box23817_8_gram22_right_eq : splitChild? row23817Orientation.signs box23817_8_gram22_run0 0 0 0 7 (160904877971539) true = box23817_8_gram22_right := by decide +kernel

private def box23817_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram22_left.bind (run row23817Orientation.signs 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120))).map Grid.toRows)
private def box23817_8_gram23_run0 : Option (Grid 12) := box23817_8_gram23_run0Rows.map Grid.ofRows
private theorem box23817_8_gram23_run0_eq : (box23817_8_gram22_left.bind (run row23817Orientation.signs 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120)) = box23817_8_gram23_run0 := by decide +kernel

private theorem box23817_8_gram23_run : box23817_8_gram22_left.bind (run row23817Orientation.signs 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120) = box23817_8_gram23_run0 :=
  box23817_8_gram23_run0_eq

private def box23817_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram23_run0 0 0 1 2 (77096188657467) false).map Grid.toRows)
private def box23817_8_gram23_left : Option (Grid 12) := box23817_8_gram23_leftRows.map Grid.ofRows
private theorem box23817_8_gram23_left_eq : splitChild? row23817Orientation.signs box23817_8_gram23_run0 0 0 1 2 (77096188657467) false = box23817_8_gram23_left := by decide +kernel

private def box23817_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram23_run0 0 0 1 2 (77096188657467) true).map Grid.toRows)
private def box23817_8_gram23_right : Option (Grid 12) := box23817_8_gram23_rightRows.map Grid.ofRows
private theorem box23817_8_gram23_right_eq : splitChild? row23817Orientation.signs box23817_8_gram23_run0 0 0 1 2 (77096188657467) true = box23817_8_gram23_right := by decide +kernel

private def box23817_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram23_left.bind (run row23817Orientation.signs 32 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031a690a0729162a241923190314321a1769162a67142614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210))).map Grid.toRows)
private def box23817_8_gram24_run0 : Option (Grid 12) := box23817_8_gram24_run0Rows.map Grid.ofRows
private theorem box23817_8_gram24_run0_eq : (box23817_8_gram23_left.bind (run row23817Orientation.signs 32 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031a690a0729162a241923190314321a1769162a67142614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210)) = box23817_8_gram24_run0 := by decide +kernel

private def box23817_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram24_run0.bind (run row23817Orientation.signs 32 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031))).map Grid.toRows)
private def box23817_8_gram24_run32 : Option (Grid 12) := box23817_8_gram24_run32Rows.map Grid.ofRows
private theorem box23817_8_gram24_run32_eq : (box23817_8_gram24_run0.bind (run row23817Orientation.signs 32 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031)) = box23817_8_gram24_run32 := by decide +kernel

private def box23817_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram24_run32.bind (run row23817Orientation.signs 7 0x41b6b18686b4b1646493945384b2))).map Grid.toRows)
private def box23817_8_gram24_run64 : Option (Grid 12) := box23817_8_gram24_run64Rows.map Grid.ofRows
private theorem box23817_8_gram24_run64_eq : (box23817_8_gram24_run32.bind (run row23817Orientation.signs 7 0x41b6b18686b4b1646493945384b2)) = box23817_8_gram24_run64 := by decide +kernel

private theorem box23817_8_gram24_run : box23817_8_gram23_left.bind (run row23817Orientation.signs 71 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031a690a0729162a241923190314321a1769162a67142614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210) = box23817_8_gram24_run64 :=
  run_from_eq row23817Orientation.signs 32 39 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031a690a0729162a241923190314321a1769162a67142614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210 box23817_8_gram24_run0_eq (run_from_eq row23817Orientation.signs 32 7 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031 box23817_8_gram24_run32_eq (box23817_8_gram24_run64_eq))

def box23817_8_gram24 : Tree 12 := .close 71 0x41b6b18686b4b1646493945384b28432543282714261432194a064a0a6909576a07697a59753904395628132867182714261a0614061a541923194a064a0a690a176a07691628132827192319031a690a0729162a241923190314321a1769162a67142614061a6419231762164216321a176916263526152605275324251a6419231762173215321502171203210
private theorem box23817_8_gram24_checked : box23817_8_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram24_run (by decide +kernel)

private def box23817_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram23_right.bind (run row23817Orientation.signs 32 0x906464939453904340615421432194a064a0a690a0769043956243614261a061406194a064a0a690a07690314321a690a0769162a671a071a641923176216421a1769162635261526052426142514051923176215321502171203210))).map Grid.toRows)
private def box23817_8_gram25_run0 : Option (Grid 12) := box23817_8_gram25_run0Rows.map Grid.ofRows
private theorem box23817_8_gram25_run0_eq : (box23817_8_gram23_right.bind (run row23817Orientation.signs 32 0x906464939453904340615421432194a064a0a690a0769043956243614261a061406194a064a0a690a07690314321a690a0769162a671a071a641923176216421a1769162635261526052426142514051923176215321502171203210)) = box23817_8_gram25_run0 := by decide +kernel

private def box23817_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram25_run0.bind (run row23817Orientation.signs 14 0x906464939453904340615421432194a064a0a690a076904395624361))).map Grid.toRows)
private def box23817_8_gram25_run32 : Option (Grid 12) := box23817_8_gram25_run32Rows.map Grid.ofRows
private theorem box23817_8_gram25_run32_eq : (box23817_8_gram25_run0.bind (run row23817Orientation.signs 14 0x906464939453904340615421432194a064a0a690a076904395624361)) = box23817_8_gram25_run32 := by decide +kernel

private theorem box23817_8_gram25_run : box23817_8_gram23_right.bind (run row23817Orientation.signs 46 0x906464939453904340615421432194a064a0a690a0769043956243614261a061406194a064a0a690a07690314321a690a0769162a671a071a641923176216421a1769162635261526052426142514051923176215321502171203210) = box23817_8_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 14 0x906464939453904340615421432194a064a0a690a0769043956243614261a061406194a064a0a690a07690314321a690a0769162a671a071a641923176216421a1769162635261526052426142514051923176215321502171203210 box23817_8_gram25_run0_eq (box23817_8_gram25_run32_eq)

def box23817_8_gram25 : Tree 12 := .close 46 0x906464939453904340615421432194a064a0a690a0769043956243614261a061406194a064a0a690a07690314321a690a0769162a671a071a641923176216421a1769162635261526052426142514051923176215321502171203210
private theorem box23817_8_gram25_checked : box23817_8_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram25_run (by decide +kernel)

def box23817_8_gram23 : Tree 12 := .split 20 0xa1769162a6419231a1769162a6419231a1769162a6419231a1769162a64192319162923176217120 1 2 (77096188657467) box23817_8_gram24 box23817_8_gram25
private theorem box23817_8_gram23_checked : box23817_8_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram23_run box23817_8_gram23_left_eq box23817_8_gram23_right_eq box23817_8_gram24_checked box23817_8_gram25_checked

private def box23817_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram22_right.bind (run row23817Orientation.signs 2 0x91629231))).map Grid.toRows)
private def box23817_8_gram26_run0 : Option (Grid 12) := box23817_8_gram26_run0Rows.map Grid.ofRows
private theorem box23817_8_gram26_run0_eq : (box23817_8_gram22_right.bind (run row23817Orientation.signs 2 0x91629231)) = box23817_8_gram26_run0 := by decide +kernel

private theorem box23817_8_gram26_run : box23817_8_gram22_right.bind (run row23817Orientation.signs 2 0x91629231) = box23817_8_gram26_run0 :=
  box23817_8_gram26_run0_eq

private def box23817_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram26_run0 0 0 1 2 (77096188657467) false).map Grid.toRows)
private def box23817_8_gram26_left : Option (Grid 12) := box23817_8_gram26_leftRows.map Grid.ofRows
private theorem box23817_8_gram26_left_eq : splitChild? row23817Orientation.signs box23817_8_gram26_run0 0 0 1 2 (77096188657467) false = box23817_8_gram26_left := by decide +kernel

private def box23817_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram26_run0 0 0 1 2 (77096188657467) true).map Grid.toRows)
private def box23817_8_gram26_right : Option (Grid 12) := box23817_8_gram26_rightRows.map Grid.ofRows
private theorem box23817_8_gram26_right_eq : splitChild? row23817Orientation.signs box23817_8_gram26_run0 0 0 1 2 (77096188657467) true = box23817_8_gram26_right := by decide +kernel

private def box23817_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram26_left.bind (run row23817Orientation.signs 32 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a176a076b3829162b132813282714261a64192317621a276a176b382b1629162635261526052813282714251a64192317621b3216321502171203210))).map Grid.toRows)
private def box23817_8_gram27_run0 : Option (Grid 12) := box23817_8_gram27_run0Rows.map Grid.ofRows
private theorem box23817_8_gram27_run0_eq : (box23817_8_gram26_left.bind (run row23817Orientation.signs 32 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a176a076b3829162b132813282714261a64192317621a276a176b382b1629162635261526052813282714251a64192317621b3216321502171203210)) = box23817_8_gram27_run0 := by decide +kernel

private def box23817_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram27_run0.bind (run row23817Orientation.signs 32 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061))).map Grid.toRows)
private def box23817_8_gram27_run32 : Option (Grid 12) := box23817_8_gram27_run32Rows.map Grid.ofRows
private theorem box23817_8_gram27_run32_eq : (box23817_8_gram27_run0.bind (run row23817Orientation.signs 32 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061)) = box23817_8_gram27_run32 := by decide +kernel

private def box23817_8_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram27_run32.bind (run row23817Orientation.signs 25 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a076))).map Grid.toRows)
private def box23817_8_gram27_run64 : Option (Grid 12) := box23817_8_gram27_run64Rows.map Grid.ofRows
private theorem box23817_8_gram27_run64_eq : (box23817_8_gram27_run32.bind (run row23817Orientation.signs 25 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a076)) = box23817_8_gram27_run64 := by decide +kernel

private theorem box23817_8_gram27_run : box23817_8_gram26_left.bind (run row23817Orientation.signs 89 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a176a076b3829162b132813282714261a64192317621a276a176b382b1629162635261526052813282714251a64192317621b3216321502171203210) = box23817_8_gram27_run64 :=
  run_from_eq row23817Orientation.signs 32 57 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a176a076b3829162b132813282714261a64192317621a276a176b382b1629162635261526052813282714251a64192317621b3216321502171203210 box23817_8_gram27_run0_eq (run_from_eq row23817Orientation.signs 32 25 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061 box23817_8_gram27_run32_eq (box23817_8_gram27_run64_eq))

def box23817_8_gram27 : Tree 12 := .close 89 0x906464939463904343b2b3828271436142614061432164b094a064a0a690a076b0614061a641903164b064a0a690a176a0769162b13281328271b261b06140619231903164b0a690b382a0729162b13281328271b261b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a176a076b3829162b132813282714261a64192317621a276a176b382b1629162635261526052813282714251a64192317621b3216321502171203210
private theorem box23817_8_gram27_checked : box23817_8_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram27_run (by decide +kernel)

private def box23817_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram26_right.bind (run row23817Orientation.signs 32 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176a07692319031a690a076a072916280328271a6419231903154214321a276a17691624261a6419231762191626352615260524251405192315321502171203210))).map Grid.toRows)
private def box23817_8_gram28_run0 : Option (Grid 12) := box23817_8_gram28_run0Rows.map Grid.ofRows
private theorem box23817_8_gram28_run0_eq : (box23817_8_gram26_right.bind (run row23817Orientation.signs 32 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176a07692319031a690a076a072916280328271a6419231903154214321a276a17691624261a6419231762191626352615260524251405192315321502171203210)) = box23817_8_gram28_run0 := by decide +kernel

private def box23817_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram28_run0.bind (run row23817Orientation.signs 23 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176))).map Grid.toRows)
private def box23817_8_gram28_run32 : Option (Grid 12) := box23817_8_gram28_run32Rows.map Grid.ofRows
private theorem box23817_8_gram28_run32_eq : (box23817_8_gram28_run0.bind (run row23817Orientation.signs 23 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176)) = box23817_8_gram28_run32 := by decide +kernel

private theorem box23817_8_gram28_run : box23817_8_gram26_right.bind (run row23817Orientation.signs 55 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176a07692319031a690a076a072916280328271a6419231903154214321a276a17691624261a6419231762191626352615260524251405192315321502171203210) = box23817_8_gram28_run32 :=
  run_from_eq row23817Orientation.signs 32 23 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176a07692319031a690a076a072916280328271a6419231903154214321a276a17691624261a6419231762191626352615260524251405192315321502171203210 box23817_8_gram28_run0_eq (box23817_8_gram28_run32_eq)

def box23817_8_gram28 : Tree 12 := .close 55 0xb094b083b9639453904343b2b3829562b3424261432194a064a0a690a07690434261a061406194a064a0a690a176a07692319031a690a076a072916280328271a6419231903154214321a276a17691624261a6419231762191626352615260524251405192315321502171203210
private theorem box23817_8_gram28_checked : box23817_8_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram28_run (by decide +kernel)

def box23817_8_gram26 : Tree 12 := .split 2 0x91629231 1 2 (77096188657467) box23817_8_gram27 box23817_8_gram28
private theorem box23817_8_gram26_checked : box23817_8_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram26_run box23817_8_gram26_left_eq box23817_8_gram26_right_eq box23817_8_gram27_checked box23817_8_gram28_checked

def box23817_8_gram22 : Tree 12 := .split 7 0x9162546192539153615253213210 0 7 (160904877971539) box23817_8_gram23 box23817_8_gram26
private theorem box23817_8_gram22_checked : box23817_8_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram22_run box23817_8_gram22_left_eq box23817_8_gram22_right_eq box23817_8_gram23_checked box23817_8_gram26_checked

def box23817_8_gram20 : Tree 12 := .split 0 0x0 1 2 (70422247599544) box23817_8_gram21 box23817_8_gram22
private theorem box23817_8_gram20_checked : box23817_8_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram20_run box23817_8_gram20_left_eq box23817_8_gram20_right_eq box23817_8_gram21_checked box23817_8_gram22_checked

def box23817_8_gram12 : Tree 12 := .split 5 0x60525021216060525021 0 7 (151663292305666) box23817_8_gram13 box23817_8_gram20
theorem box23817_8_gram12_checked : box23817_8_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram12_run box23817_8_gram12_left_eq box23817_8_gram12_right_eq box23817_8_gram13_checked box23817_8_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
