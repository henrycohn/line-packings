module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1355_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_16_gram1356_run0 : Option (Grid 12) := box27686_16_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1356_run0_eq : (box27686_16_gram1355_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_16_gram1356_run0 := by decide +kernel

private theorem box27686_16_gram1356_run : box27686_16_gram1355_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_16_gram1356_run0 :=
  box27686_16_gram1356_run0_eq

private def box27686_16_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1356_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram1356_left : Option (Grid 12) := box27686_16_gram1356_leftRows.map Grid.ofRows
private theorem box27686_16_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1356_run0 0 0 3 7 (99490919982621) false = box27686_16_gram1356_left := by decide +kernel

private def box27686_16_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1356_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram1356_right : Option (Grid 12) := box27686_16_gram1356_rightRows.map Grid.ofRows
private theorem box27686_16_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1356_run0 0 0 3 7 (99490919982621) true = box27686_16_gram1356_right := by decide +kernel

private def box27686_16_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1356_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_16_gram1357_run0 : Option (Grid 12) := box27686_16_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1357_run0_eq : (box27686_16_gram1356_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_16_gram1357_run0 := by decide +kernel

private theorem box27686_16_gram1357_run : box27686_16_gram1356_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_16_gram1357_run0 :=
  box27686_16_gram1357_run0_eq

private def box27686_16_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1357_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1357_left : Option (Grid 12) := box27686_16_gram1357_leftRows.map Grid.ofRows
private theorem box27686_16_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1357_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1357_left := by decide +kernel

private def box27686_16_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1357_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1357_right : Option (Grid 12) := box27686_16_gram1357_rightRows.map Grid.ofRows
private theorem box27686_16_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1357_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1357_right := by decide +kernel

private def box27686_16_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1357_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram1358_run0 : Option (Grid 12) := box27686_16_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1358_run0_eq : (box27686_16_gram1357_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031)) = box27686_16_gram1358_run0 := by decide +kernel

private theorem box27686_16_gram1358_run : box27686_16_gram1357_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031) = box27686_16_gram1358_run0 :=
  box27686_16_gram1358_run0_eq

private def box27686_16_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1358_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1358_left : Option (Grid 12) := box27686_16_gram1358_leftRows.map Grid.ofRows
private theorem box27686_16_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1358_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1358_left := by decide +kernel

private def box27686_16_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1358_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1358_right : Option (Grid 12) := box27686_16_gram1358_rightRows.map Grid.ofRows
private theorem box27686_16_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1358_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1358_right := by decide +kernel

private def box27686_16_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1358_left.bind (run row27686Orientation.signs 14 0x87a187318193984084a79174978387a18731819391739174978387a1))).map Grid.toRows)
private def box27686_16_gram1359_run0 : Option (Grid 12) := box27686_16_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1359_run0_eq : (box27686_16_gram1358_left.bind (run row27686Orientation.signs 14 0x87a187318193984084a79174978387a18731819391739174978387a1)) = box27686_16_gram1359_run0 := by decide +kernel

private theorem box27686_16_gram1359_run : box27686_16_gram1358_left.bind (run row27686Orientation.signs 14 0x87a187318193984084a79174978387a18731819391739174978387a1) = box27686_16_gram1359_run0 :=
  box27686_16_gram1359_run0_eq

def box27686_16_gram1359 : Tree 12 := .close 14 0x87a187318193984084a79174978387a18731819391739174978387a1
private theorem box27686_16_gram1359_checked : box27686_16_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1358_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1359_run (by decide +kernel)

private def box27686_16_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1358_right.bind (run row27686Orientation.signs 27 0x76536372765363727653637276536372b3989843503184a032708493807387a153717051403143a732a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_16_gram1360_run0 : Option (Grid 12) := box27686_16_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1360_run0_eq : (box27686_16_gram1358_right.bind (run row27686Orientation.signs 27 0x76536372765363727653637276536372b3989843503184a032708493807387a153717051403143a732a787a3a07375a1a471a371a051)) = box27686_16_gram1360_run0 := by decide +kernel

private theorem box27686_16_gram1360_run : box27686_16_gram1358_right.bind (run row27686Orientation.signs 27 0x76536372765363727653637276536372b3989843503184a032708493807387a153717051403143a732a787a3a07375a1a471a371a051) = box27686_16_gram1360_run0 :=
  box27686_16_gram1360_run0_eq

private def box27686_16_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1360_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram1360_left : Option (Grid 12) := box27686_16_gram1360_leftRows.map Grid.ofRows
private theorem box27686_16_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1360_run0 0 0 3 7 (93522188406797) false = box27686_16_gram1360_left := by decide +kernel

private def box27686_16_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1360_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram1360_right : Option (Grid 12) := box27686_16_gram1360_rightRows.map Grid.ofRows
private theorem box27686_16_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1360_run0 0 0 3 7 (93522188406797) true = box27686_16_gram1360_right := by decide +kernel

private def box27686_16_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1360_left.bind (run row27686Orientation.signs 32 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a092a097402130b398b793849381939783a2735273807398439143637287a1a0515031403184a0327043a732a78193a9838073765391439043a371537143717031))).map Grid.toRows)
private def box27686_16_gram1361_run0 : Option (Grid 12) := box27686_16_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1361_run0_eq : (box27686_16_gram1360_left.bind (run row27686Orientation.signs 32 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a092a097402130b398b793849381939783a2735273807398439143637287a1a0515031403184a0327043a732a78193a9838073765391439043a371537143717031)) = box27686_16_gram1361_run0 := by decide +kernel

private def box27686_16_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1361_run0.bind (run row27686Orientation.signs 25 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a0))).map Grid.toRows)
private def box27686_16_gram1361_run32 : Option (Grid 12) := box27686_16_gram1361_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1361_run32_eq : (box27686_16_gram1361_run0.bind (run row27686Orientation.signs 25 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a0)) = box27686_16_gram1361_run32 := by decide +kernel

private theorem box27686_16_gram1361_run : box27686_16_gram1360_left.bind (run row27686Orientation.signs 57 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a092a097402130b398b793849381939783a2735273807398439143637287a1a0515031403184a0327043a732a78193a9838073765391439043a371537143717031) = box27686_16_gram1361_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a092a097402130b398b793849381939783a2735273807398439143637287a1a0515031403184a0327043a732a78193a9838073765391439043a371537143717031 box27686_16_gram1361_run0_eq (box27686_16_gram1361_run32_eq)

def box27686_16_gram1361 : Tree 12 := .close 57 0xb1766175b753b562b162b781b2817621b398b19882a761a5b18491749783b1838273a653984376929672635287a1874184a092a097402130b398b793849381939783a2735273807398439143637287a1a0515031403184a0327043a732a78193a9838073765391439043a371537143717031
private theorem box27686_16_gram1361_checked : box27686_16_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1360_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1361_run (by decide +kernel)

private def box27686_16_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1360_right.bind (run row27686Orientation.signs 32 0x98b696758675978385739843954387a1957187418621762184a082a061a581939783a2738073a6537653914363523270213043a732a7527363725471a37153713271705175317031))).map Grid.toRows)
private def box27686_16_gram1362_run0 : Option (Grid 12) := box27686_16_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1362_run0_eq : (box27686_16_gram1360_right.bind (run row27686Orientation.signs 32 0x98b696758675978385739843954387a1957187418621762184a082a061a581939783a2738073a6537653914363523270213043a732a7527363725471a37153713271705175317031)) = box27686_16_gram1362_run0 := by decide +kernel

private def box27686_16_gram1362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1362_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783))).map Grid.toRows)
private def box27686_16_gram1362_run32 : Option (Grid 12) := box27686_16_gram1362_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1362_run32_eq : (box27686_16_gram1362_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783)) = box27686_16_gram1362_run32 := by decide +kernel

private theorem box27686_16_gram1362_run : box27686_16_gram1360_right.bind (run row27686Orientation.signs 36 0x98b696758675978385739843954387a1957187418621762184a082a061a581939783a2738073a6537653914363523270213043a732a7527363725471a37153713271705175317031) = box27686_16_gram1362_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b696758675978385739843954387a1957187418621762184a082a061a581939783a2738073a6537653914363523270213043a732a7527363725471a37153713271705175317031 box27686_16_gram1362_run0_eq (box27686_16_gram1362_run32_eq)

def box27686_16_gram1362 : Tree 12 := .close 36 0x98b696758675978385739843954387a1957187418621762184a082a061a581939783a2738073a6537653914363523270213043a732a7527363725471a37153713271705175317031
private theorem box27686_16_gram1362_checked : box27686_16_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1360_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1362_run (by decide +kernel)

def box27686_16_gram1360 : Tree 12 := .split 27 0x76536372765363727653637276536372b3989843503184a032708493807387a153717051403143a732a787a3a07375a1a471a371a051 3 7 (93522188406797) box27686_16_gram1361 box27686_16_gram1362
private theorem box27686_16_gram1360_checked : box27686_16_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1358_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1360_run box27686_16_gram1360_left_eq box27686_16_gram1360_right_eq box27686_16_gram1361_checked box27686_16_gram1362_checked

def box27686_16_gram1358 : Tree 12 := .split 12 0x819398a0a9408073403187a3a0739143a471a37143717031 1 10 (126123127244601) box27686_16_gram1359 box27686_16_gram1360
private theorem box27686_16_gram1358_checked : box27686_16_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1357_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1358_run box27686_16_gram1358_left_eq box27686_16_gram1358_right_eq box27686_16_gram1359_checked box27686_16_gram1360_checked

private def box27686_16_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1357_right.bind (run row27686Orientation.signs 7 0x4031327043a787a3a471a3717031))).map Grid.toRows)
private def box27686_16_gram1363_run0 : Option (Grid 12) := box27686_16_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1363_run0_eq : (box27686_16_gram1357_right.bind (run row27686Orientation.signs 7 0x4031327043a787a3a471a3717031)) = box27686_16_gram1363_run0 := by decide +kernel

private theorem box27686_16_gram1363_run : box27686_16_gram1357_right.bind (run row27686Orientation.signs 7 0x4031327043a787a3a471a3717031) = box27686_16_gram1363_run0 :=
  box27686_16_gram1363_run0_eq

private def box27686_16_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1363_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1363_left : Option (Grid 12) := box27686_16_gram1363_leftRows.map Grid.ofRows
private theorem box27686_16_gram1363_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1363_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1363_left := by decide +kernel

private def box27686_16_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1363_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1363_right : Option (Grid 12) := box27686_16_gram1363_rightRows.map Grid.ofRows
private theorem box27686_16_gram1363_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1363_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1363_right := by decide +kernel

private def box27686_16_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1363_left.bind (run row27686Orientation.signs 10 0x87a181939143984084a743a7807387a175a1a471))).map Grid.toRows)
private def box27686_16_gram1364_run0 : Option (Grid 12) := box27686_16_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1364_run0_eq : (box27686_16_gram1363_left.bind (run row27686Orientation.signs 10 0x87a181939143984084a743a7807387a175a1a471)) = box27686_16_gram1364_run0 := by decide +kernel

private theorem box27686_16_gram1364_run : box27686_16_gram1363_left.bind (run row27686Orientation.signs 10 0x87a181939143984084a743a7807387a175a1a471) = box27686_16_gram1364_run0 :=
  box27686_16_gram1364_run0_eq

private def box27686_16_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1364_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram1364_left : Option (Grid 12) := box27686_16_gram1364_leftRows.map Grid.ofRows
private theorem box27686_16_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1364_run0 0 0 3 7 (93522188406797) false = box27686_16_gram1364_left := by decide +kernel

private def box27686_16_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1364_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram1364_right : Option (Grid 12) := box27686_16_gram1364_rightRows.map Grid.ofRows
private theorem box27686_16_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1364_run0 0 0 3 7 (93522188406797) true = box27686_16_gram1364_right := by decide +kernel

private def box27686_16_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1364_left.bind (run row27686Orientation.signs 32 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692637292a0917497838573a2735273217398439043769287a1403184a092a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_16_gram1365_run0 : Option (Grid 12) := box27686_16_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1365_run0_eq : (box27686_16_gram1364_left.bind (run row27686Orientation.signs 32 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692637292a0917497838573a2735273217398439043769287a1403184a092a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031)) = box27686_16_gram1365_run0 := by decide +kernel

private def box27686_16_gram1365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1365_run0.bind (run row27686Orientation.signs 22 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692))).map Grid.toRows)
private def box27686_16_gram1365_run32 : Option (Grid 12) := box27686_16_gram1365_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1365_run32_eq : (box27686_16_gram1365_run0.bind (run row27686Orientation.signs 22 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692)) = box27686_16_gram1365_run32 := by decide +kernel

private theorem box27686_16_gram1365_run : box27686_16_gram1364_left.bind (run row27686Orientation.signs 54 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692637292a0917497838573a2735273217398439043769287a1403184a092a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031) = box27686_16_gram1365_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692637292a0917497838573a2735273217398439043769287a1403184a092a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031 box27686_16_gram1365_run0_eq (box27686_16_gram1365_run32_eq)

def box27686_16_gram1365 : Tree 12 := .close 54 0x409898b69675867596719571857197318621762184a082a061a5917497838073a653635287a1637081937692637292a0917497838573a2735273217398439043769287a1403184a092a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031
private theorem box27686_16_gram1365_checked : box27686_16_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1364_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1365_run (by decide +kernel)

private def box27686_16_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1364_right.bind (run row27686Orientation.signs 32 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a092a082a0a9402130849381939783a273527391439043769287a1403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437197317031))).map Grid.toRows)
private def box27686_16_gram1366_run0 : Option (Grid 12) := box27686_16_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1366_run0_eq : (box27686_16_gram1364_right.bind (run row27686Orientation.signs 32 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a092a082a0a9402130849381939783a273527391439043769287a1403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437197317031)) = box27686_16_gram1366_run0 := by decide +kernel

private def box27686_16_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1366_run0.bind (run row27686Orientation.signs 32 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a0))).map Grid.toRows)
private def box27686_16_gram1366_run32 : Option (Grid 12) := box27686_16_gram1366_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1366_run32_eq : (box27686_16_gram1366_run0.bind (run row27686Orientation.signs 32 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a0)) = box27686_16_gram1366_run32 := by decide +kernel

private theorem box27686_16_gram1366_run : box27686_16_gram1364_right.bind (run row27686Orientation.signs 64 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a092a082a0a9402130849381939783a273527391439043769287a1403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437197317031) = box27686_16_gram1366_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a092a082a0a9402130849381939783a273527391439043769287a1403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437197317031 box27686_16_gram1366_run0_eq (box27686_16_gram1366_run32_eq)

def box27686_16_gram1366 : Tree 12 := .close 64 0x409898b696758675978387a185a186217621984096b861a58193a65363529571862184a06370984091749783857382738073769296726372615287a1974184a092a082a0a9402130849381939783a273527391439043769287a1403192a03270a94043a732a78193a9839783a273a0739143a0726072a3715371437197317031
private theorem box27686_16_gram1366_checked : box27686_16_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1364_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1366_run (by decide +kernel)

def box27686_16_gram1364 : Tree 12 := .split 10 0x87a181939143984084a743a7807387a175a1a471 3 7 (93522188406797) box27686_16_gram1365 box27686_16_gram1366
private theorem box27686_16_gram1364_checked : box27686_16_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1363_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1364_run box27686_16_gram1364_left_eq box27686_16_gram1364_right_eq box27686_16_gram1365_checked box27686_16_gram1366_checked

private def box27686_16_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1363_right.bind (run row27686Orientation.signs 13 0x7653637276536372765363725471537132a7a07375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1367_run0 : Option (Grid 12) := box27686_16_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1367_run0_eq : (box27686_16_gram1363_right.bind (run row27686Orientation.signs 13 0x7653637276536372765363725471537132a7a07375a1a471a371)) = box27686_16_gram1367_run0 := by decide +kernel

private theorem box27686_16_gram1367_run : box27686_16_gram1363_right.bind (run row27686Orientation.signs 13 0x7653637276536372765363725471537132a7a07375a1a471a371) = box27686_16_gram1367_run0 :=
  box27686_16_gram1367_run0_eq

private def box27686_16_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1367_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram1367_left : Option (Grid 12) := box27686_16_gram1367_leftRows.map Grid.ofRows
private theorem box27686_16_gram1367_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1367_run0 0 0 3 7 (93522188406797) false = box27686_16_gram1367_left := by decide +kernel

private def box27686_16_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1367_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram1367_right : Option (Grid 12) := box27686_16_gram1367_rightRows.map Grid.ofRows
private theorem box27686_16_gram1367_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1367_run0 0 0 3 7 (93522188406797) true = box27686_16_gram1367_right := by decide +kernel

private def box27686_16_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1367_left.bind (run row27686Orientation.signs 32 0x96b898b696759783984387a1957197418621762184a082a0213021a761a584938193a27382738073a65376539543914363529571a0519731503198a03270a94043a732a787a35273807391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram1368_run0 : Option (Grid 12) := box27686_16_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1368_run0_eq : (box27686_16_gram1367_left.bind (run row27686Orientation.signs 32 0x96b898b696759783984387a1957197418621762184a082a0213021a761a584938193a27382738073a65376539543914363529571a0519731503198a03270a94043a732a787a35273807391436372a072a3715371437170313270)) = box27686_16_gram1368_run0 := by decide +kernel

private def box27686_16_gram1368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1368_run0.bind (run row27686Orientation.signs 13 0x96b898b696759783984387a1957197418621762184a082a02130))).map Grid.toRows)
private def box27686_16_gram1368_run32 : Option (Grid 12) := box27686_16_gram1368_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1368_run32_eq : (box27686_16_gram1368_run0.bind (run row27686Orientation.signs 13 0x96b898b696759783984387a1957197418621762184a082a02130)) = box27686_16_gram1368_run32 := by decide +kernel

private theorem box27686_16_gram1368_run : box27686_16_gram1367_left.bind (run row27686Orientation.signs 45 0x96b898b696759783984387a1957197418621762184a082a0213021a761a584938193a27382738073a65376539543914363529571a0519731503198a03270a94043a732a787a35273807391436372a072a3715371437170313270) = box27686_16_gram1368_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b696759783984387a1957197418621762184a082a0213021a761a584938193a27382738073a65376539543914363529571a0519731503198a03270a94043a732a787a35273807391436372a072a3715371437170313270 box27686_16_gram1368_run0_eq (box27686_16_gram1368_run32_eq)

def box27686_16_gram1368 : Tree 12 := .close 45 0x96b898b696759783984387a1957197418621762184a082a0213021a761a584938193a27382738073a65376539543914363529571a0519731503198a03270a94043a732a787a35273807391436372a072a3715371437170313270
private theorem box27686_16_gram1368_checked : box27686_16_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1367_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1368_run (by decide +kernel)

private def box27686_16_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1367_right.bind (run row27686Orientation.signs 32 0x96b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a198a03270a940213043a732a787a35273a0738073a072a37153717031))).map Grid.toRows)
private def box27686_16_gram1369_run0 : Option (Grid 12) := box27686_16_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1369_run0_eq : (box27686_16_gram1367_right.bind (run row27686Orientation.signs 32 0x96b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a198a03270a940213043a732a787a35273a0738073a072a37153717031)) = box27686_16_gram1369_run0 := by decide +kernel

private def box27686_16_gram1369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1369_run0.bind (run row27686Orientation.signs 4 0x96b898b696759843))).map Grid.toRows)
private def box27686_16_gram1369_run32 : Option (Grid 12) := box27686_16_gram1369_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1369_run32_eq : (box27686_16_gram1369_run0.bind (run row27686Orientation.signs 4 0x96b898b696759843)) = box27686_16_gram1369_run32 := by decide +kernel

private theorem box27686_16_gram1369_run : box27686_16_gram1367_right.bind (run row27686Orientation.signs 36 0x96b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a198a03270a940213043a732a787a35273a0738073a072a37153717031) = box27686_16_gram1369_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a198a03270a940213043a732a787a35273a0738073a072a37153717031 box27686_16_gram1369_run0_eq (box27686_16_gram1369_run32_eq)

def box27686_16_gram1369 : Tree 12 := .close 36 0x96b898b696759843957197418621762184a082a0213021a761a584938193a27382738073a6539143635252a198a03270a940213043a732a787a35273a0738073a072a37153717031
private theorem box27686_16_gram1369_checked : box27686_16_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1367_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1369_run (by decide +kernel)

def box27686_16_gram1367 : Tree 12 := .split 13 0x7653637276536372765363725471537132a7a07375a1a471a371 3 7 (93522188406797) box27686_16_gram1368 box27686_16_gram1369
private theorem box27686_16_gram1367_checked : box27686_16_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1363_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1367_run box27686_16_gram1367_left_eq box27686_16_gram1367_right_eq box27686_16_gram1368_checked box27686_16_gram1369_checked

def box27686_16_gram1363 : Tree 12 := .split 7 0x4031327043a787a3a471a3717031 1 10 (126123127244601) box27686_16_gram1364 box27686_16_gram1367
private theorem box27686_16_gram1363_checked : box27686_16_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1357_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1363_run box27686_16_gram1363_left_eq box27686_16_gram1363_right_eq box27686_16_gram1364_checked box27686_16_gram1367_checked

def box27686_16_gram1357 : Tree 12 := .split 1 0x9230 1 7 (-56861732013596) box27686_16_gram1358 box27686_16_gram1363
private theorem box27686_16_gram1357_checked : box27686_16_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1356_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1357_run box27686_16_gram1357_left_eq box27686_16_gram1357_right_eq box27686_16_gram1358_checked box27686_16_gram1363_checked

private def box27686_16_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1356_right.bind (run row27686Orientation.signs 6 0x95419230a2739143a3714371))).map Grid.toRows)
private def box27686_16_gram1370_run0 : Option (Grid 12) := box27686_16_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1370_run0_eq : (box27686_16_gram1356_right.bind (run row27686Orientation.signs 6 0x95419230a2739143a3714371)) = box27686_16_gram1370_run0 := by decide +kernel

private theorem box27686_16_gram1370_run : box27686_16_gram1356_right.bind (run row27686Orientation.signs 6 0x95419230a2739143a3714371) = box27686_16_gram1370_run0 :=
  box27686_16_gram1370_run0_eq

private def box27686_16_gram1370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1370_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram1370_left : Option (Grid 12) := box27686_16_gram1370_leftRows.map Grid.ofRows
private theorem box27686_16_gram1370_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1370_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram1370_left := by decide +kernel

private def box27686_16_gram1370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1370_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram1370_right : Option (Grid 12) := box27686_16_gram1370_rightRows.map Grid.ofRows
private theorem box27686_16_gram1370_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1370_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram1370_right := by decide +kernel

private def box27686_16_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1370_left.bind (run row27686Orientation.signs 29 0x804384a08043602184a08043615284a021305273804384a03270607253717051403184a743a7a073807375a1a471a37143713271873175317031))).map Grid.toRows)
private def box27686_16_gram1371_run0 : Option (Grid 12) := box27686_16_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1371_run0_eq : (box27686_16_gram1370_left.bind (run row27686Orientation.signs 29 0x804384a08043602184a08043615284a021305273804384a03270607253717051403184a743a7a073807375a1a471a37143713271873175317031)) = box27686_16_gram1371_run0 := by decide +kernel

private theorem box27686_16_gram1371_run : box27686_16_gram1370_left.bind (run row27686Orientation.signs 29 0x804384a08043602184a08043615284a021305273804384a03270607253717051403184a743a7a073807375a1a471a37143713271873175317031) = box27686_16_gram1371_run0 :=
  box27686_16_gram1371_run0_eq

private def box27686_16_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1371_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1371_left : Option (Grid 12) := box27686_16_gram1371_leftRows.map Grid.ofRows
private theorem box27686_16_gram1371_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1371_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1371_left := by decide +kernel

private def box27686_16_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1371_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1371_right : Option (Grid 12) := box27686_16_gram1371_rightRows.map Grid.ofRows
private theorem box27686_16_gram1371_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1371_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1371_right := by decide +kernel

private def box27686_16_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1371_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762196b861a58193975376539543914395714351a621862198406320819397839143615254715371435184a082a084905273a073807387a175a154a1a471a371a271a05187a09840))).map Grid.toRows)
private def box27686_16_gram1372_run0 : Option (Grid 12) := box27686_16_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1372_run0_eq : (box27686_16_gram1371_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762196b861a58193975376539543914395714351a621862198406320819397839143615254715371435184a082a084905273a073807387a175a154a1a471a371a271a05187a09840)) = box27686_16_gram1372_run0 := by decide +kernel

private def box27686_16_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1372_run0.bind (run row27686Orientation.signs 8 0x98b6967595718621762196b861a58193))).map Grid.toRows)
private def box27686_16_gram1372_run32 : Option (Grid 12) := box27686_16_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1372_run32_eq : (box27686_16_gram1372_run0.bind (run row27686Orientation.signs 8 0x98b6967595718621762196b861a58193)) = box27686_16_gram1372_run32 := by decide +kernel

private theorem box27686_16_gram1372_run : box27686_16_gram1371_left.bind (run row27686Orientation.signs 40 0x98b6967595718621762196b861a58193975376539543914395714351a621862198406320819397839143615254715371435184a082a084905273a073807387a175a154a1a471a371a271a05187a09840) = box27686_16_gram1372_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6967595718621762196b861a58193975376539543914395714351a621862198406320819397839143615254715371435184a082a084905273a073807387a175a154a1a471a371a271a05187a09840 box27686_16_gram1372_run0_eq (box27686_16_gram1372_run32_eq)

def box27686_16_gram1372 : Tree 12 := .close 40 0x98b6967595718621762196b861a58193975376539543914395714351a621862198406320819397839143615254715371435184a082a084905273a073807387a175a154a1a471a371a271a05187a09840
private theorem box27686_16_gram1372_checked : box27686_16_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1371_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1372_run (by decide +kernel)

private def box27686_16_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1371_right.bind (run row27686Orientation.signs 32 0x98b69675867587a397539843954385439571a35143519741854154318621762184a082a061a5a3758493a073a65376539143804363525471537184a032a098402130632043a732a7a3755273a073804375a1a471a371a271a05184a0))).map Grid.toRows)
private def box27686_16_gram1373_run0 : Option (Grid 12) := box27686_16_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1373_run0_eq : (box27686_16_gram1371_right.bind (run row27686Orientation.signs 32 0x98b69675867587a397539843954385439571a35143519741854154318621762184a082a061a5a3758493a073a65376539143804363525471537184a032a098402130632043a732a7a3755273a073804375a1a471a371a271a05184a0)) = box27686_16_gram1373_run0 := by decide +kernel

private def box27686_16_gram1373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1373_run0.bind (run row27686Orientation.signs 14 0x98b69675867587a397539843954385439571a3514351974185415431))).map Grid.toRows)
private def box27686_16_gram1373_run32 : Option (Grid 12) := box27686_16_gram1373_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1373_run32_eq : (box27686_16_gram1373_run0.bind (run row27686Orientation.signs 14 0x98b69675867587a397539843954385439571a3514351974185415431)) = box27686_16_gram1373_run32 := by decide +kernel

private theorem box27686_16_gram1373_run : box27686_16_gram1371_right.bind (run row27686Orientation.signs 46 0x98b69675867587a397539843954385439571a35143519741854154318621762184a082a061a5a3758493a073a65376539143804363525471537184a032a098402130632043a732a7a3755273a073804375a1a471a371a271a05184a0) = box27686_16_gram1373_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675867587a397539843954385439571a35143519741854154318621762184a082a061a5a3758493a073a65376539143804363525471537184a032a098402130632043a732a7a3755273a073804375a1a471a371a271a05184a0 box27686_16_gram1373_run0_eq (box27686_16_gram1373_run32_eq)

def box27686_16_gram1373 : Tree 12 := .close 46 0x98b69675867587a397539843954385439571a35143519741854154318621762184a082a061a5a3758493a073a65376539143804363525471537184a032a098402130632043a732a7a3755273a073804375a1a471a371a271a05184a0
private theorem box27686_16_gram1373_checked : box27686_16_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1371_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1373_run (by decide +kernel)

def box27686_16_gram1371 : Tree 12 := .split 29 0x804384a08043602184a08043615284a021305273804384a03270607253717051403184a743a7a073807375a1a471a37143713271873175317031 1 10 (126123127244601) box27686_16_gram1372 box27686_16_gram1373
private theorem box27686_16_gram1371_checked : box27686_16_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1370_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1371_run box27686_16_gram1371_left_eq box27686_16_gram1371_right_eq box27686_16_gram1372_checked box27686_16_gram1373_checked

private def box27686_16_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1370_right.bind (run row27686Orientation.signs 7 0x327084a732a7a471a37187317031))).map Grid.toRows)
private def box27686_16_gram1374_run0 : Option (Grid 12) := box27686_16_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1374_run0_eq : (box27686_16_gram1370_right.bind (run row27686Orientation.signs 7 0x327084a732a7a471a37187317031)) = box27686_16_gram1374_run0 := by decide +kernel

private theorem box27686_16_gram1374_run : box27686_16_gram1370_right.bind (run row27686Orientation.signs 7 0x327084a732a7a471a37187317031) = box27686_16_gram1374_run0 :=
  box27686_16_gram1374_run0_eq

private def box27686_16_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1374_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram1374_left : Option (Grid 12) := box27686_16_gram1374_leftRows.map Grid.ofRows
private theorem box27686_16_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1374_run0 0 0 1 10 (126123127244601) false = box27686_16_gram1374_left := by decide +kernel

private def box27686_16_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1374_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram1374_right : Option (Grid 12) := box27686_16_gram1374_rightRows.map Grid.ofRows
private theorem box27686_16_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1374_run0 0 0 1 10 (126123127244601) true = box27686_16_gram1374_right := by decide +kernel

private def box27686_16_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1374_left.bind (run row27686Orientation.signs 11 0xa05150313270807354715371705187a375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1375_run0 : Option (Grid 12) := box27686_16_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1375_run0_eq : (box27686_16_gram1374_left.bind (run row27686Orientation.signs 11 0xa05150313270807354715371705187a375a1a471a371)) = box27686_16_gram1375_run0 := by decide +kernel

private theorem box27686_16_gram1375_run : box27686_16_gram1374_left.bind (run row27686Orientation.signs 11 0xa05150313270807354715371705187a375a1a471a371) = box27686_16_gram1375_run0 :=
  box27686_16_gram1375_run0_eq

private def box27686_16_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1375_run0 0 0 3 7 (105459651558444) false).map Grid.toRows)
private def box27686_16_gram1375_left : Option (Grid 12) := box27686_16_gram1375_leftRows.map Grid.ofRows
private theorem box27686_16_gram1375_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1375_run0 0 0 3 7 (105459651558444) false = box27686_16_gram1375_left := by decide +kernel

private def box27686_16_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1375_run0 0 0 3 7 (105459651558444) true).map Grid.toRows)
private def box27686_16_gram1375_right : Option (Grid 12) := box27686_16_gram1375_rightRows.map Grid.ofRows
private theorem box27686_16_gram1375_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1375_run0 0 0 3 7 (105459651558444) true = box27686_16_gram1375_right := by decide +kernel

private def box27686_16_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1375_left.bind (run row27686Orientation.signs 32 0x98b69675867595717621984096b861a597838573807398437692967287a19731a621862184a092a082a0a980a94021308493819397838273807391439043615252a1a271403132709840213043a732a787a35273a073a371703184a03270))).map Grid.toRows)
private def box27686_16_gram1376_run0 : Option (Grid 12) := box27686_16_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1376_run0_eq : (box27686_16_gram1375_left.bind (run row27686Orientation.signs 32 0x98b69675867595717621984096b861a597838573807398437692967287a19731a621862184a092a082a0a980a94021308493819397838273807391439043615252a1a271403132709840213043a732a787a35273a073a371703184a03270)) = box27686_16_gram1376_run0 := by decide +kernel

private def box27686_16_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1376_run0.bind (run row27686Orientation.signs 15 0x98b69675867595717621984096b861a597838573807398437692967287a1))).map Grid.toRows)
private def box27686_16_gram1376_run32 : Option (Grid 12) := box27686_16_gram1376_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1376_run32_eq : (box27686_16_gram1376_run0.bind (run row27686Orientation.signs 15 0x98b69675867595717621984096b861a597838573807398437692967287a1)) = box27686_16_gram1376_run32 := by decide +kernel

private theorem box27686_16_gram1376_run : box27686_16_gram1375_left.bind (run row27686Orientation.signs 47 0x98b69675867595717621984096b861a597838573807398437692967287a19731a621862184a092a082a0a980a94021308493819397838273807391439043615252a1a271403132709840213043a732a787a35273a073a371703184a03270) = box27686_16_gram1376_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b69675867595717621984096b861a597838573807398437692967287a19731a621862184a092a082a0a980a94021308493819397838273807391439043615252a1a271403132709840213043a732a787a35273a073a371703184a03270 box27686_16_gram1376_run0_eq (box27686_16_gram1376_run32_eq)

def box27686_16_gram1376 : Tree 12 := .close 47 0x98b69675867595717621984096b861a597838573807398437692967287a19731a621862184a092a082a0a980a94021308493819397838273807391439043615252a1a271403132709840213043a732a787a35273a073a371703184a03270
private theorem box27686_16_gram1376_checked : box27686_16_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1375_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1376_run (by decide +kernel)

private def box27686_16_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1375_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a58073984387a1a271a621862184a082a0a980a94021308193954391438043615252a19571a271403184a032709840213043a732a75273a0738073a371537132719731703184a0))).map Grid.toRows)
private def box27686_16_gram1377_run0 : Option (Grid 12) := box27686_16_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1377_run0_eq : (box27686_16_gram1375_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a58073984387a1a271a621862184a082a0a980a94021308193954391438043615252a19571a271403184a032709840213043a732a75273a0738073a371537132719731703184a0)) = box27686_16_gram1377_run0 := by decide +kernel

private def box27686_16_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1377_run0.bind (run row27686Orientation.signs 9 0x862182a086b996b896a561a58073984387a1))).map Grid.toRows)
private def box27686_16_gram1377_run32 : Option (Grid 12) := box27686_16_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1377_run32_eq : (box27686_16_gram1377_run0.bind (run row27686Orientation.signs 9 0x862182a086b996b896a561a58073984387a1)) = box27686_16_gram1377_run32 := by decide +kernel

private theorem box27686_16_gram1377_run : box27686_16_gram1375_right.bind (run row27686Orientation.signs 41 0x862182a086b996b896a561a58073984387a1a271a621862184a082a0a980a94021308193954391438043615252a19571a271403184a032709840213043a732a75273a0738073a371537132719731703184a0) = box27686_16_gram1377_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862182a086b996b896a561a58073984387a1a271a621862184a082a0a980a94021308193954391438043615252a19571a271403184a032709840213043a732a75273a0738073a371537132719731703184a0 box27686_16_gram1377_run0_eq (box27686_16_gram1377_run32_eq)

def box27686_16_gram1377 : Tree 12 := .close 41 0x862182a086b996b896a561a58073984387a1a271a621862184a082a0a980a94021308193954391438043615252a19571a271403184a032709840213043a732a75273a0738073a371537132719731703184a0
private theorem box27686_16_gram1377_checked : box27686_16_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1375_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1377_run (by decide +kernel)

def box27686_16_gram1375 : Tree 12 := .split 11 0xa05150313270807354715371705187a375a1a471a371 3 7 (105459651558444) box27686_16_gram1376 box27686_16_gram1377
private theorem box27686_16_gram1375_checked : box27686_16_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1374_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1375_run box27686_16_gram1375_left_eq box27686_16_gram1375_right_eq box27686_16_gram1376_checked box27686_16_gram1377_checked

private def box27686_16_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1374_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a761a5807376a270a29571a271a0515031a62184a0327021a7807397539143a072615252a154715371a271527170514031213043a732a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_16_gram1378_run0 : Option (Grid 12) := box27686_16_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1378_run0_eq : (box27686_16_gram1374_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a761a5807376a270a29571a271a0515031a62184a0327021a7807397539143a072615252a154715371a271527170514031213043a732a787a3a07375a1a471a371)) = box27686_16_gram1378_run0 := by decide +kernel

private def box27686_16_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1378_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a7))).map Grid.toRows)
private def box27686_16_gram1378_run32 : Option (Grid 12) := box27686_16_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1378_run32_eq : (box27686_16_gram1378_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a7)) = box27686_16_gram1378_run32 := by decide +kernel

private theorem box27686_16_gram1378_run : box27686_16_gram1374_right.bind (run row27686Orientation.signs 52 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a761a5807376a270a29571a271a0515031a62184a0327021a7807397539143a072615252a154715371a271527170514031213043a732a787a3a07375a1a471a371) = box27686_16_gram1378_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a761a5807376a270a29571a271a0515031a62184a0327021a7807397539143a072615252a154715371a271527170514031213043a732a787a3a07375a1a471a371 box27686_16_gram1378_run0_eq (box27686_16_gram1378_run32_eq)

def box27686_16_gram1378 : Tree 12 := .close 52 0x81628132826186b996b821a798b6967561759753a2718621762182a03270984097409540213021a761a5807376a270a29571a271a0515031a62184a0327021a7807397539143a072615252a154715371a271527170514031213043a732a787a3a07375a1a471a371
private theorem box27686_16_gram1378_checked : box27686_16_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1374_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1378_run (by decide +kernel)

def box27686_16_gram1374 : Tree 12 := .split 7 0x327084a732a7a471a37187317031 1 10 (126123127244601) box27686_16_gram1375 box27686_16_gram1378
private theorem box27686_16_gram1374_checked : box27686_16_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1370_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1374_run box27686_16_gram1374_left_eq box27686_16_gram1374_right_eq box27686_16_gram1375_checked box27686_16_gram1378_checked

def box27686_16_gram1370 : Tree 12 := .split 6 0x95419230a2739143a3714371 1 7 (-56861732013596) box27686_16_gram1371 box27686_16_gram1374
private theorem box27686_16_gram1370_checked : box27686_16_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1356_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1370_run box27686_16_gram1370_left_eq box27686_16_gram1370_right_eq box27686_16_gram1371_checked box27686_16_gram1374_checked

def box27686_16_gram1356 : Tree 12 := .split 3 0xa051507375a1 3 7 (99490919982621) box27686_16_gram1357 box27686_16_gram1370
theorem box27686_16_gram1356_checked : box27686_16_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1355_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1356_run box27686_16_gram1356_left_eq box27686_16_gram1356_right_eq box27686_16_gram1357_checked box27686_16_gram1370_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
