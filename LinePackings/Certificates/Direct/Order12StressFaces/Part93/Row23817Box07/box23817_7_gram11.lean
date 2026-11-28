module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.Bounds

/-! # Gram checks for row 23817 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23817_7_gram11_run : box23817_7_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_7_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_7_gram10_left

private def box23817_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram10_left 0 0 1 2 (82969764997616) false).map Grid.toRows)
private def box23817_7_gram11_left : Option (Grid 12) := box23817_7_gram11_leftRows.map Grid.ofRows
private theorem box23817_7_gram11_left_eq : splitChild? row23817Orientation.signs box23817_7_gram10_left 0 0 1 2 (82969764997616) false = box23817_7_gram11_left := by decide +kernel

private def box23817_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram10_left 0 0 1 2 (82969764997616) true).map Grid.toRows)
private def box23817_7_gram11_right : Option (Grid 12) := box23817_7_gram11_rightRows.map Grid.ofRows
private theorem box23817_7_gram11_right_eq : splitChild? row23817Orientation.signs box23817_7_gram10_left 0 0 1 2 (82969764997616) true = box23817_7_gram11_right := by decide +kernel

private def box23817_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram11_left.bind (run row23817Orientation.signs 5 0x60525021216060525021))).map Grid.toRows)
private def box23817_7_gram12_run0 : Option (Grid 12) := box23817_7_gram12_run0Rows.map Grid.ofRows
private theorem box23817_7_gram12_run0_eq : (box23817_7_gram11_left.bind (run row23817Orientation.signs 5 0x60525021216060525021)) = box23817_7_gram12_run0 := by decide +kernel

private theorem box23817_7_gram12_run : box23817_7_gram11_left.bind (run row23817Orientation.signs 5 0x60525021216060525021) = box23817_7_gram12_run0 :=
  box23817_7_gram12_run0_eq

private def box23817_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram12_run0 0 0 0 7 (151083806727917) false).map Grid.toRows)
private def box23817_7_gram12_left : Option (Grid 12) := box23817_7_gram12_leftRows.map Grid.ofRows
private theorem box23817_7_gram12_left_eq : splitChild? row23817Orientation.signs box23817_7_gram12_run0 0 0 0 7 (151083806727917) false = box23817_7_gram12_left := by decide +kernel

private def box23817_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram12_run0 0 0 0 7 (151083806727917) true).map Grid.toRows)
private def box23817_7_gram12_right : Option (Grid 12) := box23817_7_gram12_rightRows.map Grid.ofRows
private theorem box23817_7_gram12_right_eq : splitChild? row23817Orientation.signs box23817_7_gram12_run0 0 0 0 7 (151083806727917) true = box23817_7_gram12_right := by decide +kernel

private def box23817_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram12_left.bind (run row23817Orientation.signs 1 0x7620))).map Grid.toRows)
private def box23817_7_gram13_run0 : Option (Grid 12) := box23817_7_gram13_run0Rows.map Grid.ofRows
private theorem box23817_7_gram13_run0_eq : (box23817_7_gram12_left.bind (run row23817Orientation.signs 1 0x7620)) = box23817_7_gram13_run0 := by decide +kernel

private theorem box23817_7_gram13_run : box23817_7_gram12_left.bind (run row23817Orientation.signs 1 0x7620) = box23817_7_gram13_run0 :=
  box23817_7_gram13_run0_eq

private def box23817_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram13_run0 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23817_7_gram13_left : Option (Grid 12) := box23817_7_gram13_leftRows.map Grid.ofRows
private theorem box23817_7_gram13_left_eq : splitChild? row23817Orientation.signs box23817_7_gram13_run0 0 0 1 2 (69521482537192) false = box23817_7_gram13_left := by decide +kernel

private def box23817_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram13_run0 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23817_7_gram13_right : Option (Grid 12) := box23817_7_gram13_rightRows.map Grid.ofRows
private theorem box23817_7_gram13_right_eq : splitChild? row23817Orientation.signs box23817_7_gram13_run0 0 0 1 2 (69521482537192) true = box23817_7_gram13_right := by decide +kernel

private def box23817_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram13_left.bind (run row23817Orientation.signs 32 0x76a1a6907160a096a176a076a693a3726052a6719031762150217160216076206310a396a29691626052a671a64192317621502171602160762073206310a17691639153635260523251a6417621532150219160216071206120))).map Grid.toRows)
private def box23817_7_gram14_run0 : Option (Grid 12) := box23817_7_gram14_run0Rows.map Grid.ofRows
private theorem box23817_7_gram14_run0_eq : (box23817_7_gram13_left.bind (run row23817Orientation.signs 32 0x76a1a6907160a096a176a076a693a3726052a6719031762150217160216076206310a396a29691626052a671a64192317621502171602160762073206310a17691639153635260523251a6417621532150219160216071206120)) = box23817_7_gram14_run0 := by decide +kernel

private def box23817_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram14_run0.bind (run row23817Orientation.signs 13 0x76a1a6907160a096a176a076a693a3726052a671903176215021))).map Grid.toRows)
private def box23817_7_gram14_run32 : Option (Grid 12) := box23817_7_gram14_run32Rows.map Grid.ofRows
private theorem box23817_7_gram14_run32_eq : (box23817_7_gram14_run0.bind (run row23817Orientation.signs 13 0x76a1a6907160a096a176a076a693a3726052a671903176215021)) = box23817_7_gram14_run32 := by decide +kernel

private theorem box23817_7_gram14_run : box23817_7_gram13_left.bind (run row23817Orientation.signs 45 0x76a1a6907160a096a176a076a693a3726052a6719031762150217160216076206310a396a29691626052a671a64192317621502171602160762073206310a17691639153635260523251a6417621532150219160216071206120) = box23817_7_gram14_run32 :=
  run_from_eq row23817Orientation.signs 32 13 0x76a1a6907160a096a176a076a693a3726052a6719031762150217160216076206310a396a29691626052a671a64192317621502171602160762073206310a17691639153635260523251a6417621532150219160216071206120 box23817_7_gram14_run0_eq (box23817_7_gram14_run32_eq)

def box23817_7_gram14 : Tree 12 := .close 45 0x76a1a6907160a096a176a076a693a3726052a6719031762150217160216076206310a396a29691626052a671a64192317621502171602160762073206310a17691639153635260523251a6417621532150219160216071206120
private theorem box23817_7_gram14_checked : box23817_7_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram14_run (by decide +kernel)

private def box23817_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram13_right.bind (run row23817Orientation.signs 14 0x91629231916292319162923191606352615260527132632150213210))).map Grid.toRows)
private def box23817_7_gram15_run0 : Option (Grid 12) := box23817_7_gram15_run0Rows.map Grid.ofRows
private theorem box23817_7_gram15_run0_eq : (box23817_7_gram13_right.bind (run row23817Orientation.signs 14 0x91629231916292319162923191606352615260527132632150213210)) = box23817_7_gram15_run0 := by decide +kernel

private theorem box23817_7_gram15_run : box23817_7_gram13_right.bind (run row23817Orientation.signs 14 0x91629231916292319162923191606352615260527132632150213210) = box23817_7_gram15_run0 :=
  box23817_7_gram15_run0_eq

private def box23817_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram15_run0 0 0 0 7 (141807212783574) false).map Grid.toRows)
private def box23817_7_gram15_left : Option (Grid 12) := box23817_7_gram15_leftRows.map Grid.ofRows
private theorem box23817_7_gram15_left_eq : splitChild? row23817Orientation.signs box23817_7_gram15_run0 0 0 0 7 (141807212783574) false = box23817_7_gram15_left := by decide +kernel

private def box23817_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram15_run0 0 0 0 7 (141807212783574) true).map Grid.toRows)
private def box23817_7_gram15_right : Option (Grid 12) := box23817_7_gram15_rightRows.map Grid.ofRows
private theorem box23817_7_gram15_right_eq : splitChild? row23817Orientation.signs box23817_7_gram15_run0 0 0 0 7 (141807212783574) true = box23817_7_gram15_right := by decide +kernel

private def box23817_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram15_left.bind (run row23817Orientation.signs 15 0x76a0a690a096a076a693a372a072a396a296a67192317621732176207120))).map Grid.toRows)
private def box23817_7_gram16_run0 : Option (Grid 12) := box23817_7_gram16_run0Rows.map Grid.ofRows
private theorem box23817_7_gram16_run0_eq : (box23817_7_gram15_left.bind (run row23817Orientation.signs 15 0x76a0a690a096a076a693a372a072a396a296a67192317621732176207120)) = box23817_7_gram16_run0 := by decide +kernel

private theorem box23817_7_gram16_run : box23817_7_gram15_left.bind (run row23817Orientation.signs 15 0x76a0a690a096a076a693a372a072a396a296a67192317621732176207120) = box23817_7_gram16_run0 :=
  box23817_7_gram16_run0_eq

def box23817_7_gram16 : Tree 12 := .close 15 0x76a0a690a096a076a693a372a072a396a296a67192317621732176207120
private theorem box23817_7_gram16_checked : box23817_7_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram16_run (by decide +kernel)

private theorem box23817_7_gram17_run : box23817_7_gram15_right.bind (run row23817Orientation.signs 0 0x0) = box23817_7_gram15_right :=
  run_from_zero row23817Orientation.signs 0 box23817_7_gram15_right

private def box23817_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram15_right 0 0 1 2 (76245623767404) false).map Grid.toRows)
private def box23817_7_gram17_left : Option (Grid 12) := box23817_7_gram17_leftRows.map Grid.ofRows
private theorem box23817_7_gram17_left_eq : splitChild? row23817Orientation.signs box23817_7_gram15_right 0 0 1 2 (76245623767404) false = box23817_7_gram17_left := by decide +kernel

private def box23817_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram15_right 0 0 1 2 (76245623767404) true).map Grid.toRows)
private def box23817_7_gram17_right : Option (Grid 12) := box23817_7_gram17_rightRows.map Grid.ofRows
private theorem box23817_7_gram17_right_eq : splitChild? row23817Orientation.signs box23817_7_gram15_right 0 0 1 2 (76245623767404) true = box23817_7_gram17_right := by decide +kernel

private def box23817_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram17_left.bind (run row23817Orientation.signs 20 0x32a7a396a296a276a693a372a67192317621a296916263526152a671923176217321632171203210))).map Grid.toRows)
private def box23817_7_gram18_run0 : Option (Grid 12) := box23817_7_gram18_run0Rows.map Grid.ofRows
private theorem box23817_7_gram18_run0_eq : (box23817_7_gram17_left.bind (run row23817Orientation.signs 20 0x32a7a396a296a276a693a372a67192317621a296916263526152a671923176217321632171203210)) = box23817_7_gram18_run0 := by decide +kernel

private theorem box23817_7_gram18_run : box23817_7_gram17_left.bind (run row23817Orientation.signs 20 0x32a7a396a296a276a693a372a67192317621a296916263526152a671923176217321632171203210) = box23817_7_gram18_run0 :=
  box23817_7_gram18_run0_eq

def box23817_7_gram18 : Tree 12 := .close 20 0x32a7a396a296a276a693a372a67192317621a296916263526152a671923176217321632171203210
private theorem box23817_7_gram18_checked : box23817_7_gram18.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram18_run (by decide +kernel)

private def box23817_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram17_right.bind (run row23817Orientation.signs 18 0xa096a076a693a372a67176a9a396a296975360527532a671762173215321502171203210))).map Grid.toRows)
private def box23817_7_gram19_run0 : Option (Grid 12) := box23817_7_gram19_run0Rows.map Grid.ofRows
private theorem box23817_7_gram19_run0_eq : (box23817_7_gram17_right.bind (run row23817Orientation.signs 18 0xa096a076a693a372a67176a9a396a296975360527532a671762173215321502171203210)) = box23817_7_gram19_run0 := by decide +kernel

private theorem box23817_7_gram19_run : box23817_7_gram17_right.bind (run row23817Orientation.signs 18 0xa096a076a693a372a67176a9a396a296975360527532a671762173215321502171203210) = box23817_7_gram19_run0 :=
  box23817_7_gram19_run0_eq

def box23817_7_gram19 : Tree 12 := .close 18 0xa096a076a693a372a67176a9a396a296975360527532a671762173215321502171203210
private theorem box23817_7_gram19_checked : box23817_7_gram19.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram19_run (by decide +kernel)

def box23817_7_gram17 : Tree 12 := .split 0 0x0 1 2 (76245623767404) box23817_7_gram18 box23817_7_gram19
private theorem box23817_7_gram17_checked : box23817_7_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram17_run box23817_7_gram17_left_eq box23817_7_gram17_right_eq box23817_7_gram18_checked box23817_7_gram19_checked

def box23817_7_gram15 : Tree 12 := .split 14 0x91629231916292319162923191606352615260527132632150213210 0 7 (141807212783574) box23817_7_gram16 box23817_7_gram17
private theorem box23817_7_gram15_checked : box23817_7_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram15_run box23817_7_gram15_left_eq box23817_7_gram15_right_eq box23817_7_gram16_checked box23817_7_gram17_checked

def box23817_7_gram13 : Tree 12 := .split 1 0x7620 1 2 (69521482537192) box23817_7_gram14 box23817_7_gram15
private theorem box23817_7_gram13_checked : box23817_7_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram13_run box23817_7_gram13_left_eq box23817_7_gram13_right_eq box23817_7_gram14_checked box23817_7_gram15_checked

private theorem box23817_7_gram20_run : box23817_7_gram12_right.bind (run row23817Orientation.signs 0 0x0) = box23817_7_gram12_right :=
  run_from_zero row23817Orientation.signs 0 box23817_7_gram12_right

private def box23817_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram12_right 0 0 1 2 (69521482537192) false).map Grid.toRows)
private def box23817_7_gram20_left : Option (Grid 12) := box23817_7_gram20_leftRows.map Grid.ofRows
private theorem box23817_7_gram20_left_eq : splitChild? row23817Orientation.signs box23817_7_gram12_right 0 0 1 2 (69521482537192) false = box23817_7_gram20_left := by decide +kernel

private def box23817_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram12_right 0 0 1 2 (69521482537192) true).map Grid.toRows)
private def box23817_7_gram20_right : Option (Grid 12) := box23817_7_gram20_rightRows.map Grid.ofRows
private theorem box23817_7_gram20_right_eq : splitChild? row23817Orientation.signs box23817_7_gram12_right 0 0 1 2 (69521482537192) true = box23817_7_gram20_right := by decide +kernel

private def box23817_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram20_left.bind (run row23817Orientation.signs 32 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271a641923176215021716021607620a17691626052a64192317621b3215021716021607620a176916260523251a641923176215021916021607120612042103210))).map Grid.toRows)
private def box23817_7_gram21_run0 : Option (Grid 12) := box23817_7_gram21_run0Rows.map Grid.ofRows
private theorem box23817_7_gram21_run0_eq : (box23817_7_gram20_left.bind (run row23817Orientation.signs 32 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271a641923176215021716021607620a17691626052a64192317621b3215021716021607620a176916260523251a641923176215021916021607120612042103210)) = box23817_7_gram21_run0 := by decide +kernel

private def box23817_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram21_run0.bind (run row23817Orientation.signs 32 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271))).map Grid.toRows)
private def box23817_7_gram21_run32 : Option (Grid 12) := box23817_7_gram21_run32Rows.map Grid.ofRows
private theorem box23817_7_gram21_run32_eq : (box23817_7_gram21_run0.bind (run row23817Orientation.signs 32 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271)) = box23817_7_gram21_run32 := by decide +kernel

private def box23817_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram21_run32.bind (run row23817Orientation.signs 32 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b132))).map Grid.toRows)
private def box23817_7_gram21_run64 : Option (Grid 12) := box23817_7_gram21_run64Rows.map Grid.ofRows
private theorem box23817_7_gram21_run64_eq : (box23817_7_gram21_run32.bind (run row23817Orientation.signs 32 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b132)) = box23817_7_gram21_run64 := by decide +kernel

private def box23817_7_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram21_run64.bind (run row23817Orientation.signs 22 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b132))).map Grid.toRows)
private def box23817_7_gram21_run96 : Option (Grid 12) := box23817_7_gram21_run96Rows.map Grid.ofRows
private theorem box23817_7_gram21_run96_eq : (box23817_7_gram21_run64.bind (run row23817Orientation.signs 22 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b132)) = box23817_7_gram21_run96 := by decide +kernel

private theorem box23817_7_gram21_run : box23817_7_gram20_left.bind (run row23817Orientation.signs 118 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271a641923176215021716021607620a17691626052a64192317621b3215021716021607620a176916260523251a641923176215021916021607120612042103210) = box23817_7_gram21_run96 :=
  run_from_eq row23817Orientation.signs 32 86 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271a641923176215021716021607620a17691626052a64192317621b3215021716021607620a176916260523251a641923176215021916021607120612042103210 box23817_7_gram21_run0_eq (run_from_eq row23817Orientation.signs 32 54 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271 box23817_7_gram21_run32_eq (run_from_eq row23817Orientation.signs 32 22 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b132 box23817_7_gram21_run64_eq (box23817_7_gram21_run96_eq)))

def box23817_7_gram21 : Tree 12 := .close 118 0xa0646493946343b2b38282714361b2614261a0614061a641432164b094a064a0a690a176a076a1b4b1a4b13281328271b261b061a0614061a641903164b064a0ba90a690b960a176a076b963b3829162b13281328271b06192319031a690b1607160b382a072b3629162b13281328271a2419231903176217160216076206310a276a176b382916260528132827142614061a641923176215021716021607620a176a0769162605281328271a641923176215021716021607620a17691626052a64192317621b3215021716021607620a176916260523251a641923176215021916021607120612042103210
private theorem box23817_7_gram21_checked : box23817_7_gram21.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram21_run (by decide +kernel)

private def box23817_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram20_right.bind (run row23817Orientation.signs 4 0x5461916061523210))).map Grid.toRows)
private def box23817_7_gram22_run0 : Option (Grid 12) := box23817_7_gram22_run0Rows.map Grid.ofRows
private theorem box23817_7_gram22_run0_eq : (box23817_7_gram20_right.bind (run row23817Orientation.signs 4 0x5461916061523210)) = box23817_7_gram22_run0 := by decide +kernel

private theorem box23817_7_gram22_run : box23817_7_gram20_right.bind (run row23817Orientation.signs 4 0x5461916061523210) = box23817_7_gram22_run0 :=
  box23817_7_gram22_run0_eq

private def box23817_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram22_run0 0 0 0 7 (160360400672260) false).map Grid.toRows)
private def box23817_7_gram22_left : Option (Grid 12) := box23817_7_gram22_leftRows.map Grid.ofRows
private theorem box23817_7_gram22_left_eq : splitChild? row23817Orientation.signs box23817_7_gram22_run0 0 0 0 7 (160360400672260) false = box23817_7_gram22_left := by decide +kernel

private def box23817_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram22_run0 0 0 0 7 (160360400672260) true).map Grid.toRows)
private def box23817_7_gram22_right : Option (Grid 12) := box23817_7_gram22_rightRows.map Grid.ofRows
private theorem box23817_7_gram22_right_eq : splitChild? row23817Orientation.signs box23817_7_gram22_run0 0 0 0 7 (160360400672260) true = box23817_7_gram22_right := by decide +kernel

private def box23817_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram22_left.bind (run row23817Orientation.signs 4 0x9162923191629231))).map Grid.toRows)
private def box23817_7_gram23_run0 : Option (Grid 12) := box23817_7_gram23_run0Rows.map Grid.ofRows
private theorem box23817_7_gram23_run0_eq : (box23817_7_gram22_left.bind (run row23817Orientation.signs 4 0x9162923191629231)) = box23817_7_gram23_run0 := by decide +kernel

private theorem box23817_7_gram23_run : box23817_7_gram22_left.bind (run row23817Orientation.signs 4 0x9162923191629231) = box23817_7_gram23_run0 :=
  box23817_7_gram23_run0_eq

private def box23817_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram23_run0 0 0 1 2 (76245623767404) false).map Grid.toRows)
private def box23817_7_gram23_left : Option (Grid 12) := box23817_7_gram23_leftRows.map Grid.ofRows
private theorem box23817_7_gram23_left_eq : splitChild? row23817Orientation.signs box23817_7_gram23_run0 0 0 1 2 (76245623767404) false = box23817_7_gram23_left := by decide +kernel

private def box23817_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram23_run0 0 0 1 2 (76245623767404) true).map Grid.toRows)
private def box23817_7_gram23_right : Option (Grid 12) := box23817_7_gram23_rightRows.map Grid.ofRows
private theorem box23817_7_gram23_right_eq : splitChild? row23817Orientation.signs box23817_7_gram23_run0 0 0 1 2 (76245623767404) true = box23817_7_gram23_right := by decide +kernel

private def box23817_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram23_left.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690a076a0619031a690b382a172a0729162a64192319031b3214321a29691628132a671426140619231762164216321916261526052827142519231502171203210))).map Grid.toRows)
private def box23817_7_gram24_run0 : Option (Grid 12) := box23817_7_gram24_run0Rows.map Grid.ofRows
private theorem box23817_7_gram24_run0_eq : (box23817_7_gram23_left.bind (run row23817Orientation.signs 32 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690a076a0619031a690b382a172a0729162a64192319031b3214321a29691628132a671426140619231762164216321916261526052827142519231502171203210)) = box23817_7_gram24_run0 := by decide +kernel

private def box23817_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram24_run0.bind (run row23817Orientation.signs 21 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690))).map Grid.toRows)
private def box23817_7_gram24_run32 : Option (Grid 12) := box23817_7_gram24_run32Rows.map Grid.ofRows
private theorem box23817_7_gram24_run32_eq : (box23817_7_gram24_run0.bind (run row23817Orientation.signs 21 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690)) = box23817_7_gram24_run32 := by decide +kernel

private theorem box23817_7_gram24_run : box23817_7_gram23_left.bind (run row23817Orientation.signs 53 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690a076a0619031a690b382a172a0729162a64192319031b3214321a29691628132a671426140619231762164216321916261526052827142519231502171203210) = box23817_7_gram24_run32 :=
  run_from_eq row23817Orientation.signs 32 21 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690a076a0619031a690b382a172a0729162a64192319031b3214321a29691628132a671426140619231762164216321916261526052827142519231502171203210 box23817_7_gram24_run0_eq (box23817_7_gram24_run32_eq)

def box23817_7_gram24 : Tree 12 := .close 53 0x104343b2b38282b1b26142614061432164a0a690a0769043b142b13243614261a061406194a064a0a690a076a0619031a690b382a172a0729162a64192319031b3214321a29691628132a671426140619231762164216321916261526052827142519231502171203210
private theorem box23817_7_gram24_checked : box23817_7_gram24.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram24_run (by decide +kernel)

private def box23817_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram23_right.bind (run row23817Orientation.signs 32 0xa690a670a096a0769043436194a064a0a690a096a07690314321a690a0769162a671a0714261a6419231762164216321a17691626152605242514051a64192317621502171203210))).map Grid.toRows)
private def box23817_7_gram25_run0 : Option (Grid 12) := box23817_7_gram25_run0Rows.map Grid.ofRows
private theorem box23817_7_gram25_run0_eq : (box23817_7_gram23_right.bind (run row23817Orientation.signs 32 0xa690a670a096a0769043436194a064a0a690a096a07690314321a690a0769162a671a0714261a6419231762164216321a17691626152605242514051a64192317621502171203210)) = box23817_7_gram25_run0 := by decide +kernel

private def box23817_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram25_run0.bind (run row23817Orientation.signs 4 0xa690a670a096a076))).map Grid.toRows)
private def box23817_7_gram25_run32 : Option (Grid 12) := box23817_7_gram25_run32Rows.map Grid.ofRows
private theorem box23817_7_gram25_run32_eq : (box23817_7_gram25_run0.bind (run row23817Orientation.signs 4 0xa690a670a096a076)) = box23817_7_gram25_run32 := by decide +kernel

private theorem box23817_7_gram25_run : box23817_7_gram23_right.bind (run row23817Orientation.signs 36 0xa690a670a096a0769043436194a064a0a690a096a07690314321a690a0769162a671a0714261a6419231762164216321a17691626152605242514051a64192317621502171203210) = box23817_7_gram25_run32 :=
  run_from_eq row23817Orientation.signs 32 4 0xa690a670a096a0769043436194a064a0a690a096a07690314321a690a0769162a671a0714261a6419231762164216321a17691626152605242514051a64192317621502171203210 box23817_7_gram25_run0_eq (box23817_7_gram25_run32_eq)

def box23817_7_gram25 : Tree 12 := .close 36 0xa690a670a096a0769043436194a064a0a690a096a07690314321a690a0769162a671a0714261a6419231762164216321a17691626152605242514051a64192317621502171203210
private theorem box23817_7_gram25_checked : box23817_7_gram25.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram25_run (by decide +kernel)

def box23817_7_gram23 : Tree 12 := .split 4 0x9162923191629231 1 2 (76245623767404) box23817_7_gram24 box23817_7_gram25
private theorem box23817_7_gram23_checked : box23817_7_gram23.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram23_run box23817_7_gram23_left_eq box23817_7_gram23_right_eq box23817_7_gram24_checked box23817_7_gram25_checked

private def box23817_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram22_right.bind (run row23817Orientation.signs 5 0x91629231b32191629231))).map Grid.toRows)
private def box23817_7_gram26_run0 : Option (Grid 12) := box23817_7_gram26_run0Rows.map Grid.ofRows
private theorem box23817_7_gram26_run0_eq : (box23817_7_gram22_right.bind (run row23817Orientation.signs 5 0x91629231b32191629231)) = box23817_7_gram26_run0 := by decide +kernel

private theorem box23817_7_gram26_run : box23817_7_gram22_right.bind (run row23817Orientation.signs 5 0x91629231b32191629231) = box23817_7_gram26_run0 :=
  box23817_7_gram26_run0_eq

private def box23817_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram26_run0 0 0 1 2 (76245623767404) false).map Grid.toRows)
private def box23817_7_gram26_left : Option (Grid 12) := box23817_7_gram26_leftRows.map Grid.ofRows
private theorem box23817_7_gram26_left_eq : splitChild? row23817Orientation.signs box23817_7_gram26_run0 0 0 1 2 (76245623767404) false = box23817_7_gram26_left := by decide +kernel

private def box23817_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram26_run0 0 0 1 2 (76245623767404) true).map Grid.toRows)
private def box23817_7_gram26_right : Option (Grid 12) := box23817_7_gram26_rightRows.map Grid.ofRows
private theorem box23817_7_gram26_right_eq : splitChild? row23817Orientation.signs box23817_7_gram26_run0 0 0 1 2 (76245623767404) true = box23817_7_gram26_right := by decide +kernel

private def box23817_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram26_left.bind (run row23817Orientation.signs 32 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a276a176a076b3829162b13281328271b2614261a641923176216321a176b382b182b1629162635261526052813282714251a64192317621502171203210))).map Grid.toRows)
private def box23817_7_gram27_run0 : Option (Grid 12) := box23817_7_gram27_run0Rows.map Grid.ofRows
private theorem box23817_7_gram27_run0_eq : (box23817_7_gram26_left.bind (run row23817Orientation.signs 32 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a276a176a076b3829162b13281328271b2614261a641923176216321a176b382b182b1629162635261526052813282714251a64192317621502171203210)) = box23817_7_gram27_run0 := by decide +kernel

private def box23817_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram27_run0.bind (run row23817Orientation.signs 32 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a641))).map Grid.toRows)
private def box23817_7_gram27_run32 : Option (Grid 12) := box23817_7_gram27_run32Rows.map Grid.ofRows
private theorem box23817_7_gram27_run32_eq : (box23817_7_gram27_run0.bind (run row23817Orientation.signs 32 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a641)) = box23817_7_gram27_run32 := by decide +kernel

private def box23817_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram27_run32.bind (run row23817Orientation.signs 12 0x216561b4649343b2b13243614261432194b064b094a064a0))).map Grid.toRows)
private def box23817_7_gram27_run64 : Option (Grid 12) := box23817_7_gram27_run64Rows.map Grid.ofRows
private theorem box23817_7_gram27_run64_eq : (box23817_7_gram27_run32.bind (run row23817Orientation.signs 12 0x216561b4649343b2b13243614261432194b064b094a064a0)) = box23817_7_gram27_run64 := by decide +kernel

private theorem box23817_7_gram27_run : box23817_7_gram26_left.bind (run row23817Orientation.signs 76 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a276a176a076b3829162b13281328271b2614261a641923176216321a176b382b182b1629162635261526052813282714251a64192317621502171203210) = box23817_7_gram27_run64 :=
  run_from_eq row23817Orientation.signs 32 44 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a276a176a076b3829162b13281328271b2614261a641923176216321a176b382b182b1629162635261526052813282714251a64192317621502171203210 box23817_7_gram27_run0_eq (run_from_eq row23817Orientation.signs 32 12 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a641 box23817_7_gram27_run32_eq (box23817_7_gram27_run64_eq))

def box23817_7_gram27 : Tree 12 := .close 76 0x216561b4649343b2b13243614261432194b064b094a064a0a690a076b963b3828271b261b06140619031b32164b0a690a0729162b13281328271b0614061a2419231903164b0a176b3829162b13281328271b261b061a6419231a276a176a076b3829162b13281328271b2614261a641923176216321a176b382b182b1629162635261526052813282714251a64192317621502171203210
private theorem box23817_7_gram27_checked : box23817_7_gram27.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram27_run (by decide +kernel)

private def box23817_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram26_right.bind (run row23817Orientation.signs 32 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031a176a076b38291628132827142614061a6419231762163214321a176b1629162b06263526152605281328271426142514051a641923176215321502171203210))).map Grid.toRows)
private def box23817_7_gram28_run0 : Option (Grid 12) := box23817_7_gram28_run0Rows.map Grid.ofRows
private theorem box23817_7_gram28_run0_eq : (box23817_7_gram26_right.bind (run row23817Orientation.signs 32 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031a176a076b38291628132827142614061a6419231762163214321a176b1629162b06263526152605281328271426142514051a641923176215321502171203210)) = box23817_7_gram28_run0 := by decide +kernel

private def box23817_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram28_run0.bind (run row23817Orientation.signs 32 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031))).map Grid.toRows)
private def box23817_7_gram28_run32 : Option (Grid 12) := box23817_7_gram28_run32Rows.map Grid.ofRows
private theorem box23817_7_gram28_run32_eq : (box23817_7_gram28_run0.bind (run row23817Orientation.signs 32 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031)) = box23817_7_gram28_run32 := by decide +kernel

private def box23817_7_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram28_run32.bind (run row23817Orientation.signs 9 0xa64164b0a690a176a076a1b4b0839043b382))).map Grid.toRows)
private def box23817_7_gram28_run64 : Option (Grid 12) := box23817_7_gram28_run64Rows.map Grid.ofRows
private theorem box23817_7_gram28_run64_eq : (box23817_7_gram28_run32.bind (run row23817Orientation.signs 9 0xa64164b0a690a176a076a1b4b0839043b382)) = box23817_7_gram28_run64 := by decide +kernel

private theorem box23817_7_gram28_run : box23817_7_gram26_right.bind (run row23817Orientation.signs 73 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031a176a076b38291628132827142614061a6419231762163214321a176b1629162b06263526152605281328271426142514051a641923176215321502171203210) = box23817_7_gram28_run64 :=
  run_from_eq row23817Orientation.signs 32 41 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031a176a076b38291628132827142614061a6419231762163214321a176b1629162b06263526152605281328271426142514051a641923176215321502171203210 box23817_7_gram28_run0_eq (run_from_eq row23817Orientation.signs 32 9 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031 box23817_7_gram28_run32_eq (box23817_7_gram28_run64_eq))

def box23817_7_gram28 : Tree 12 := .close 73 0xa64164b0a690a176a076a1b4b0839043b382b342b13280324361b2614261a64164b094a064a0ba90a690b960a176a076b963b382b1328271b261b0619031b321a690a0729162b13281328271a24192319031a176a076b38291628132827142614061a6419231762163214321a176b1629162b06263526152605281328271426142514051a641923176215321502171203210
private theorem box23817_7_gram28_checked : box23817_7_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram28_run (by decide +kernel)

def box23817_7_gram26 : Tree 12 := .split 5 0x91629231b32191629231 1 2 (76245623767404) box23817_7_gram27 box23817_7_gram28
private theorem box23817_7_gram26_checked : box23817_7_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram26_run box23817_7_gram26_left_eq box23817_7_gram26_right_eq box23817_7_gram27_checked box23817_7_gram28_checked

def box23817_7_gram22 : Tree 12 := .split 4 0x5461916061523210 0 7 (160360400672260) box23817_7_gram23 box23817_7_gram26
private theorem box23817_7_gram22_checked : box23817_7_gram22.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram22_run box23817_7_gram22_left_eq box23817_7_gram22_right_eq box23817_7_gram23_checked box23817_7_gram26_checked

def box23817_7_gram20 : Tree 12 := .split 0 0x0 1 2 (69521482537192) box23817_7_gram21 box23817_7_gram22
private theorem box23817_7_gram20_checked : box23817_7_gram20.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram20_run box23817_7_gram20_left_eq box23817_7_gram20_right_eq box23817_7_gram21_checked box23817_7_gram22_checked

def box23817_7_gram12 : Tree 12 := .split 5 0x60525021216060525021 0 7 (151083806727917) box23817_7_gram13 box23817_7_gram20
private theorem box23817_7_gram12_checked : box23817_7_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram12_run box23817_7_gram12_left_eq box23817_7_gram12_right_eq box23817_7_gram13_checked box23817_7_gram20_checked

private def box23817_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram11_right.bind (run row23817Orientation.signs 19 0x4261425121303210213032102130321082312130321054612130321061522130321021303210))).map Grid.toRows)
private def box23817_7_gram29_run0 : Option (Grid 12) := box23817_7_gram29_run0Rows.map Grid.ofRows
private theorem box23817_7_gram29_run0_eq : (box23817_7_gram11_right.bind (run row23817Orientation.signs 19 0x4261425121303210213032102130321082312130321054612130321061522130321021303210)) = box23817_7_gram29_run0 := by decide +kernel

private theorem box23817_7_gram29_run : box23817_7_gram11_right.bind (run row23817Orientation.signs 19 0x4261425121303210213032102130321082312130321054612130321061522130321021303210) = box23817_7_gram29_run0 :=
  box23817_7_gram29_run0_eq

private def box23817_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram29_run0 0 0 0 7 (151083806727917) false).map Grid.toRows)
private def box23817_7_gram29_left : Option (Grid 12) := box23817_7_gram29_leftRows.map Grid.ofRows
private theorem box23817_7_gram29_left_eq : splitChild? row23817Orientation.signs box23817_7_gram29_run0 0 0 0 7 (151083806727917) false = box23817_7_gram29_left := by decide +kernel

private def box23817_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram29_run0 0 0 0 7 (151083806727917) true).map Grid.toRows)
private def box23817_7_gram29_right : Option (Grid 12) := box23817_7_gram29_rightRows.map Grid.ofRows
private theorem box23817_7_gram29_right_eq : splitChild? row23817Orientation.signs box23817_7_gram29_run0 0 0 0 7 (151083806727917) true = box23817_7_gram29_right := by decide +kernel

private def box23817_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram29_left.bind (run row23817Orientation.signs 3 0x813282717120))).map Grid.toRows)
private def box23817_7_gram30_run0 : Option (Grid 12) := box23817_7_gram30_run0Rows.map Grid.ofRows
private theorem box23817_7_gram30_run0_eq : (box23817_7_gram29_left.bind (run row23817Orientation.signs 3 0x813282717120)) = box23817_7_gram30_run0 := by decide +kernel

private theorem box23817_7_gram30_run : box23817_7_gram29_left.bind (run row23817Orientation.signs 3 0x813282717120) = box23817_7_gram30_run0 :=
  box23817_7_gram30_run0_eq

private def box23817_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram30_run0 0 0 1 2 (92501184551429) false).map Grid.toRows)
private def box23817_7_gram30_left : Option (Grid 12) := box23817_7_gram30_leftRows.map Grid.ofRows
private theorem box23817_7_gram30_left_eq : splitChild? row23817Orientation.signs box23817_7_gram30_run0 0 0 1 2 (92501184551429) false = box23817_7_gram30_left := by decide +kernel

private def box23817_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram30_run0 0 0 1 2 (92501184551429) true).map Grid.toRows)
private def box23817_7_gram30_right : Option (Grid 12) := box23817_7_gram30_rightRows.map Grid.ofRows
private theorem box23817_7_gram30_right_eq : splitChild? row23817Orientation.signs box23817_7_gram30_run0 0 0 1 2 (92501184551429) true = box23817_7_gram30_right := by decide +kernel

private def box23817_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram30_left.bind (run row23817Orientation.signs 22 0xa693a672a37276a9a396a296a671923176219160975391536352615260527532713273215321502171203210))).map Grid.toRows)
private def box23817_7_gram31_run0 : Option (Grid 12) := box23817_7_gram31_run0Rows.map Grid.ofRows
private theorem box23817_7_gram31_run0_eq : (box23817_7_gram30_left.bind (run row23817Orientation.signs 22 0xa693a672a37276a9a396a296a671923176219160975391536352615260527532713273215321502171203210)) = box23817_7_gram31_run0 := by decide +kernel

private theorem box23817_7_gram31_run : box23817_7_gram30_left.bind (run row23817Orientation.signs 22 0xa693a672a37276a9a396a296a671923176219160975391536352615260527532713273215321502171203210) = box23817_7_gram31_run0 :=
  box23817_7_gram31_run0_eq

def box23817_7_gram31 : Tree 12 := .close 22 0xa693a672a37276a9a396a296a671923176219160975391536352615260527532713273215321502171203210
private theorem box23817_7_gram31_checked : box23817_7_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram31_run (by decide +kernel)

private def box23817_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram30_right.bind (run row23817Orientation.signs 32 0x97a497537532537174517321532194b07120321074a9b09894a773858073b9639863985397539453b382b362b0626352605286327532743254327132867182714261425140518531823186217621542173216321532143215021213071203210))).map Grid.toRows)
private def box23817_7_gram32_run0 : Option (Grid 12) := box23817_7_gram32_run0Rows.map Grid.ofRows
private theorem box23817_7_gram32_run0_eq : (box23817_7_gram30_right.bind (run row23817Orientation.signs 32 0x97a497537532537174517321532194b07120321074a9b09894a773858073b9639863985397539453b382b362b0626352605286327532743254327132867182714261425140518531823186217621542173216321532143215021213071203210)) = box23817_7_gram32_run0 := by decide +kernel

private def box23817_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram32_run0.bind (run row23817Orientation.signs 16 0x97a497537532537174517321532194b07120321074a9b09894a773858073b963))).map Grid.toRows)
private def box23817_7_gram32_run32 : Option (Grid 12) := box23817_7_gram32_run32Rows.map Grid.ofRows
private theorem box23817_7_gram32_run32_eq : (box23817_7_gram32_run0.bind (run row23817Orientation.signs 16 0x97a497537532537174517321532194b07120321074a9b09894a773858073b963)) = box23817_7_gram32_run32 := by decide +kernel

private theorem box23817_7_gram32_run : box23817_7_gram30_right.bind (run row23817Orientation.signs 48 0x97a497537532537174517321532194b07120321074a9b09894a773858073b9639863985397539453b382b362b0626352605286327532743254327132867182714261425140518531823186217621542173216321532143215021213071203210) = box23817_7_gram32_run32 :=
  run_from_eq row23817Orientation.signs 32 16 0x97a497537532537174517321532194b07120321074a9b09894a773858073b9639863985397539453b382b362b0626352605286327532743254327132867182714261425140518531823186217621542173216321532143215021213071203210 box23817_7_gram32_run0_eq (box23817_7_gram32_run32_eq)

def box23817_7_gram32 : Tree 12 := .close 48 0x97a497537532537174517321532194b07120321074a9b09894a773858073b9639863985397539453b382b362b0626352605286327532743254327132867182714261425140518531823186217621542173216321532143215021213071203210
private theorem box23817_7_gram32_checked : box23817_7_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram32_run (by decide +kernel)

def box23817_7_gram30 : Tree 12 := .split 3 0x813282717120 1 2 (92501184551429) box23817_7_gram31 box23817_7_gram32
private theorem box23817_7_gram30_checked : box23817_7_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram30_run box23817_7_gram30_left_eq box23817_7_gram30_right_eq box23817_7_gram31_checked box23817_7_gram32_checked

private def box23817_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram29_right.bind (run row23817Orientation.signs 9 0x813282718132827175328132827173217120))).map Grid.toRows)
private def box23817_7_gram33_run0 : Option (Grid 12) := box23817_7_gram33_run0Rows.map Grid.ofRows
private theorem box23817_7_gram33_run0_eq : (box23817_7_gram29_right.bind (run row23817Orientation.signs 9 0x813282718132827175328132827173217120)) = box23817_7_gram33_run0 := by decide +kernel

private theorem box23817_7_gram33_run : box23817_7_gram29_right.bind (run row23817Orientation.signs 9 0x813282718132827175328132827173217120) = box23817_7_gram33_run0 :=
  box23817_7_gram33_run0_eq

private def box23817_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram33_run0 0 0 1 2 (92501184551429) false).map Grid.toRows)
private def box23817_7_gram33_left : Option (Grid 12) := box23817_7_gram33_leftRows.map Grid.ofRows
private theorem box23817_7_gram33_left_eq : splitChild? row23817Orientation.signs box23817_7_gram33_run0 0 0 1 2 (92501184551429) false = box23817_7_gram33_left := by decide +kernel

private def box23817_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram33_run0 0 0 1 2 (92501184551429) true).map Grid.toRows)
private def box23817_7_gram33_right : Option (Grid 12) := box23817_7_gram33_rightRows.map Grid.ofRows
private theorem box23817_7_gram33_right_eq : splitChild? row23817Orientation.signs box23817_7_gram33_run0 0 0 1 2 (92501184551429) true = box23817_7_gram33_right := by decide +kernel

private def box23817_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram33_left.bind (run row23817Orientation.signs 16 0xa641a176a64176216421432164b0b06263526152605240515321502171203210))).map Grid.toRows)
private def box23817_7_gram34_run0 : Option (Grid 12) := box23817_7_gram34_run0Rows.map Grid.ofRows
private theorem box23817_7_gram34_run0_eq : (box23817_7_gram33_left.bind (run row23817Orientation.signs 16 0xa641a176a64176216421432164b0b06263526152605240515321502171203210)) = box23817_7_gram34_run0 := by decide +kernel

private theorem box23817_7_gram34_run : box23817_7_gram33_left.bind (run row23817Orientation.signs 16 0xa641a176a64176216421432164b0b06263526152605240515321502171203210) = box23817_7_gram34_run0 :=
  box23817_7_gram34_run0_eq

private def box23817_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram34_run0 0 0 0 7 (160360400672260) false).map Grid.toRows)
private def box23817_7_gram34_left : Option (Grid 12) := box23817_7_gram34_leftRows.map Grid.ofRows
private theorem box23817_7_gram34_left_eq : splitChild? row23817Orientation.signs box23817_7_gram34_run0 0 0 0 7 (160360400672260) false = box23817_7_gram34_left := by decide +kernel

private def box23817_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram34_run0 0 0 0 7 (160360400672260) true).map Grid.toRows)
private def box23817_7_gram34_right : Option (Grid 12) := box23817_7_gram34_rightRows.map Grid.ofRows
private theorem box23817_7_gram34_right_eq : splitChild? row23817Orientation.signs box23817_7_gram34_run0 0 0 0 7 (160360400672260) true = box23817_7_gram34_right := by decide +kernel

private def box23817_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram34_left.bind (run row23817Orientation.signs 19 0x60a7a096a67590434361a54194a064a0a690a176a076a061a690a0767532a071762173217120))).map Grid.toRows)
private def box23817_7_gram35_run0 : Option (Grid 12) := box23817_7_gram35_run0Rows.map Grid.ofRows
private theorem box23817_7_gram35_run0_eq : (box23817_7_gram34_left.bind (run row23817Orientation.signs 19 0x60a7a096a67590434361a54194a064a0a690a176a076a061a690a0767532a071762173217120)) = box23817_7_gram35_run0 := by decide +kernel

private theorem box23817_7_gram35_run : box23817_7_gram34_left.bind (run row23817Orientation.signs 19 0x60a7a096a67590434361a54194a064a0a690a176a076a061a690a0767532a071762173217120) = box23817_7_gram35_run0 :=
  box23817_7_gram35_run0_eq

def box23817_7_gram35 : Tree 12 := .close 19 0x60a7a096a67590434361a54194a064a0a690a176a076a061a690a0767532a071762173217120
private theorem box23817_7_gram35_checked : box23817_7_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram35_run (by decide +kernel)

private def box23817_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram34_right.bind (run row23817Orientation.signs 32 0x90649453904343b243614261406164b094a064a0a690a076b0839043b382b342827143614261a0618061406194a064a0a690a640a176a076a690a07681328271a07176217120))).map Grid.toRows)
private def box23817_7_gram36_run0 : Option (Grid 12) := box23817_7_gram36_run0Rows.map Grid.ofRows
private theorem box23817_7_gram36_run0_eq : (box23817_7_gram34_right.bind (run row23817Orientation.signs 32 0x90649453904343b243614261406164b094a064a0a690a076b0839043b382b342827143614261a0618061406194a064a0a690a640a176a076a690a07681328271a07176217120)) = box23817_7_gram36_run0 := by decide +kernel

private def box23817_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram36_run0.bind (run row23817Orientation.signs 3 0x906494539043))).map Grid.toRows)
private def box23817_7_gram36_run32 : Option (Grid 12) := box23817_7_gram36_run32Rows.map Grid.ofRows
private theorem box23817_7_gram36_run32_eq : (box23817_7_gram36_run0.bind (run row23817Orientation.signs 3 0x906494539043)) = box23817_7_gram36_run32 := by decide +kernel

private theorem box23817_7_gram36_run : box23817_7_gram34_right.bind (run row23817Orientation.signs 35 0x90649453904343b243614261406164b094a064a0a690a076b0839043b382b342827143614261a0618061406194a064a0a690a640a176a076a690a07681328271a07176217120) = box23817_7_gram36_run32 :=
  run_from_eq row23817Orientation.signs 32 3 0x90649453904343b243614261406164b094a064a0a690a076b0839043b382b342827143614261a0618061406194a064a0a690a640a176a076a690a07681328271a07176217120 box23817_7_gram36_run0_eq (box23817_7_gram36_run32_eq)

def box23817_7_gram36 : Tree 12 := .close 35 0x90649453904343b243614261406164b094a064a0a690a076b0839043b382b342827143614261a0618061406194a064a0a690a640a176a076a690a07681328271a07176217120
private theorem box23817_7_gram36_checked : box23817_7_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram36_run (by decide +kernel)

def box23817_7_gram34 : Tree 12 := .split 16 0xa641a176a64176216421432164b0b06263526152605240515321502171203210 0 7 (160360400672260) box23817_7_gram35 box23817_7_gram36
private theorem box23817_7_gram34_checked : box23817_7_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram34_run box23817_7_gram34_left_eq box23817_7_gram34_right_eq box23817_7_gram35_checked box23817_7_gram36_checked

private def box23817_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram33_right.bind (run row23817Orientation.signs 32 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b96021307120321094a77385b0838073b9639753b382b182b362b162b062635261526052b342753281327132827174514051853182315421732153215021213071203210))).map Grid.toRows)
private def box23817_7_gram37_run0 : Option (Grid 12) := box23817_7_gram37_run0Rows.map Grid.ofRows
private theorem box23817_7_gram37_run0_eq : (box23817_7_gram33_right.bind (run row23817Orientation.signs 32 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b96021307120321094a77385b0838073b9639753b382b182b362b162b062635261526052b342753281327132827174514051853182315421732153215021213071203210)) = box23817_7_gram37_run0 := by decide +kernel

private def box23817_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram37_run0.bind (run row23817Orientation.signs 32 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b9602130))).map Grid.toRows)
private def box23817_7_gram37_run32 : Option (Grid 12) := box23817_7_gram37_run32Rows.map Grid.ofRows
private theorem box23817_7_gram37_run32_eq : (box23817_7_gram37_run0.bind (run row23817Orientation.signs 32 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b9602130)) = box23817_7_gram37_run32 := by decide +kernel

private def box23817_7_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram37_run32.bind (run row23817Orientation.signs 12 0x2074407270427432427142614061432164b0427021303210))).map Grid.toRows)
private def box23817_7_gram37_run64 : Option (Grid 12) := box23817_7_gram37_run64Rows.map Grid.ofRows
private theorem box23817_7_gram37_run64_eq : (box23817_7_gram37_run32.bind (run row23817Orientation.signs 12 0x2074407270427432427142614061432164b0427021303210)) = box23817_7_gram37_run64 := by decide +kernel

private theorem box23817_7_gram37_run : box23817_7_gram33_right.bind (run row23817Orientation.signs 76 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b96021307120321094a77385b0838073b9639753b382b182b362b162b062635261526052b342753281327132827174514051853182315421732153215021213071203210) = box23817_7_gram37_run64 :=
  run_from_eq row23817Orientation.signs 32 44 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b96021307120321094a77385b0838073b9639753b382b182b362b162b062635261526052b342753281327132827174514051853182315421732153215021213071203210 box23817_7_gram37_run0_eq (run_from_eq row23817Orientation.signs 32 12 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b9602130 box23817_7_gram37_run32_eq (box23817_7_gram37_run64_eq))

def box23817_7_gram37 : Tree 12 := .close 76 0x2074407270427432427142614061432164b042702130321074a9b09894a797a4b963986398539753b382b3626352615260528532753271328032867182717461b261405186318231762173215321502194b064b0b96021307120321094a77385b0838073b9639753b382b182b362b162b062635261526052b342753281327132827174514051853182315421732153215021213071203210
private theorem box23817_7_gram37_checked : box23817_7_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram37_run (by decide +kernel)

def box23817_7_gram33 : Tree 12 := .split 9 0x813282718132827175328132827173217120 1 2 (92501184551429) box23817_7_gram34 box23817_7_gram37
private theorem box23817_7_gram33_checked : box23817_7_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram33_run box23817_7_gram33_left_eq box23817_7_gram33_right_eq box23817_7_gram34_checked box23817_7_gram37_checked

def box23817_7_gram29 : Tree 12 := .split 19 0x4261425121303210213032102130321082312130321054612130321061522130321021303210 0 7 (151083806727917) box23817_7_gram30 box23817_7_gram33
private theorem box23817_7_gram29_checked : box23817_7_gram29.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram29_run box23817_7_gram29_left_eq box23817_7_gram29_right_eq box23817_7_gram30_checked box23817_7_gram33_checked

def box23817_7_gram11 : Tree 12 := .split 0 0x0 1 2 (82969764997616) box23817_7_gram12 box23817_7_gram29
theorem box23817_7_gram11_checked : box23817_7_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram11_run box23817_7_gram11_left_eq box23817_7_gram11_right_eq box23817_7_gram12_checked box23817_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
