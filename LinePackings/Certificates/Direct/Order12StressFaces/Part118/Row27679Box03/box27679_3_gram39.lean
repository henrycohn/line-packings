module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram13_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_3_gram39_run0 : Option (Grid 12) := box27679_3_gram39_run0Rows.map Grid.ofRows
private theorem box27679_3_gram39_run0_eq : (box27679_3_gram13_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_3_gram39_run0 := by decide +kernel

private theorem box27679_3_gram39_run : box27679_3_gram13_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_3_gram39_run0 :=
  box27679_3_gram39_run0_eq

private def box27679_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram39_run0 0 0 1 7 (-122416966178589) false).map Grid.toRows)
private def box27679_3_gram39_left : Option (Grid 12) := box27679_3_gram39_leftRows.map Grid.ofRows
private theorem box27679_3_gram39_left_eq : splitChild? row27679Orientation.signs box27679_3_gram39_run0 0 0 1 7 (-122416966178589) false = box27679_3_gram39_left := by decide +kernel

private def box27679_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram39_run0 0 0 1 7 (-122416966178589) true).map Grid.toRows)
private def box27679_3_gram39_right : Option (Grid 12) := box27679_3_gram39_rightRows.map Grid.ofRows
private theorem box27679_3_gram39_right_eq : splitChild? row27679Orientation.signs box27679_3_gram39_run0 0 0 1 7 (-122416966178589) true = box27679_3_gram39_right := by decide +kernel

private def box27679_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram39_left.bind (run row27679Orientation.signs 32 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175bab584547185a775a375bab5402130b79350735471974075baa397b79390739740b540b08480437041504170314031a387b0838473547143718271327173417531))).map Grid.toRows)
private def box27679_3_gram40_run0 : Option (Grid 12) := box27679_3_gram40_run0Rows.map Grid.ofRows
private theorem box27679_3_gram40_run0_eq : (box27679_3_gram39_left.bind (run row27679Orientation.signs 32 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175bab584547185a775a375bab5402130b79350735471974075baa397b79390739740b540b08480437041504170314031a387b0838473547143718271327173417531)) = box27679_3_gram40_run0 := by decide +kernel

private def box27679_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram40_run0.bind (run row27679Orientation.signs 32 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175ba))).map Grid.toRows)
private def box27679_3_gram40_run32 : Option (Grid 12) := box27679_3_gram40_run32Rows.map Grid.ofRows
private theorem box27679_3_gram40_run32_eq : (box27679_3_gram40_run0.bind (run row27679Orientation.signs 32 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175ba)) = box27679_3_gram40_run32 := by decide +kernel

private def box27679_3_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram40_run32.bind (run row27679Orientation.signs 2 0x75ba85a7))).map Grid.toRows)
private def box27679_3_gram40_run64 : Option (Grid 12) := box27679_3_gram40_run64Rows.map Grid.ofRows
private theorem box27679_3_gram40_run64_eq : (box27679_3_gram40_run32.bind (run row27679Orientation.signs 2 0x75ba85a7)) = box27679_3_gram40_run64 := by decide +kernel

private theorem box27679_3_gram40_run : box27679_3_gram39_left.bind (run row27679Orientation.signs 66 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175bab584547185a775a375bab5402130b79350735471974075baa397b79390739740b540b08480437041504170314031a387b0838473547143718271327173417531) = box27679_3_gram40_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175bab584547185a775a375bab5402130b79350735471974075baa397b79390739740b540b08480437041504170314031a387b0838473547143718271327173417531 box27679_3_gram40_run0_eq (run_from_eq row27679Orientation.signs 32 2 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175ba box27679_3_gram40_run32_eq (box27679_3_gram40_run64_eq))

private def box27679_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram40_run64 0 0 3 4 (178656272255001) false).map Grid.toRows)
private def box27679_3_gram40_left : Option (Grid 12) := box27679_3_gram40_leftRows.map Grid.ofRows
private theorem box27679_3_gram40_left_eq : splitChild? row27679Orientation.signs box27679_3_gram40_run64 0 0 3 4 (178656272255001) false = box27679_3_gram40_left := by decide +kernel

private def box27679_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram40_run64 0 0 3 4 (178656272255001) true).map Grid.toRows)
private def box27679_3_gram40_right : Option (Grid 12) := box27679_3_gram40_rightRows.map Grid.ofRows
private theorem box27679_3_gram40_right_eq : splitChild? row27679Orientation.signs box27679_3_gram40_run64 0 0 3 4 (178656272255001) true = box27679_3_gram40_right := by decide +kernel

private def box27679_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram40_left.bind (run row27679Orientation.signs 32 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475b584b084b054a054b793a973a07390735471b490974075bab5a785a7b3a7b7a5a475a375b584b084a854a354a0548473507390438043704354715371a3414031))).map Grid.toRows)
private def box27679_3_gram41_run0 : Option (Grid 12) := box27679_3_gram41_run0Rows.map Grid.ofRows
private theorem box27679_3_gram41_run0_eq : (box27679_3_gram40_left.bind (run row27679Orientation.signs 32 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475b584b084b054a054b793a973a07390735471b490974075bab5a785a7b3a7b7a5a475a375b584b084a854a354a0548473507390438043704354715371a3414031)) = box27679_3_gram41_run0 := by decide +kernel

private def box27679_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram41_run0.bind (run row27679Orientation.signs 12 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475))).map Grid.toRows)
private def box27679_3_gram41_run32 : Option (Grid 12) := box27679_3_gram41_run32Rows.map Grid.ofRows
private theorem box27679_3_gram41_run32_eq : (box27679_3_gram41_run0.bind (run row27679Orientation.signs 12 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475)) = box27679_3_gram41_run32 := by decide +kernel

private theorem box27679_3_gram41_run : box27679_3_gram40_left.bind (run row27679Orientation.signs 44 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475b584b084b054a054b793a973a07390735471b490974075bab5a785a7b3a7b7a5a475a375b584b084a854a354a0548473507390438043704354715371a3414031) = box27679_3_gram41_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475b584b084b054a054b793a973a07390735471b490974075bab5a785a7b3a7b7a5a475a375b584b084a854a354a0548473507390438043704354715371a3414031 box27679_3_gram41_run0_eq (box27679_3_gram41_run32_eq)

def box27679_3_gram41 : Tree 12 := .close 44 0xa875a8b485b4a873847354717351a4b0b49075baa0b9a475b584b084b054a054b793a973a07390735471b490974075bab5a785a7b3a7b7a5a475a375b584b084a854a354a0548473507390438043704354715371a3414031
private theorem box27679_3_gram41_checked : box27679_3_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram41_run (by decide +kernel)

private def box27679_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram40_right.bind (run row27679Orientation.signs 2 0x71437341))).map Grid.toRows)
private def box27679_3_gram42_run0 : Option (Grid 12) := box27679_3_gram42_run0Rows.map Grid.ofRows
private theorem box27679_3_gram42_run0_eq : (box27679_3_gram40_right.bind (run row27679Orientation.signs 2 0x71437341)) = box27679_3_gram42_run0 := by decide +kernel

private theorem box27679_3_gram42_run : box27679_3_gram40_right.bind (run row27679Orientation.signs 2 0x71437341) = box27679_3_gram42_run0 :=
  box27679_3_gram42_run0_eq

def box27679_3_gram42 : Tree 12 := .close 2 0x71437341
private theorem box27679_3_gram42_checked : box27679_3_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram42_run (by decide +kernel)

def box27679_3_gram40 : Tree 12 := .split 66 0x75ba85a7a475a175b584a854547175ba85a7a475b584a854547175ba85a7a475b5845471a8212130321075ba85a7a175b58454712130321075ba85a7b5848573547175bab584547185a775a375bab5402130b79350735471974075baa397b79390739740b540b08480437041504170314031a387b0838473547143718271327173417531 3 4 (178656272255001) box27679_3_gram41 box27679_3_gram42
private theorem box27679_3_gram40_checked : box27679_3_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram40_run box27679_3_gram40_left_eq box27679_3_gram40_right_eq box27679_3_gram41_checked box27679_3_gram42_checked

private def box27679_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram39_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_3_gram43_run0 : Option (Grid 12) := box27679_3_gram43_run0Rows.map Grid.ofRows
private theorem box27679_3_gram43_run0_eq : (box27679_3_gram39_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_3_gram43_run0 := by decide +kernel

private theorem box27679_3_gram43_run : box27679_3_gram39_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_3_gram43_run0 :=
  box27679_3_gram43_run0_eq

private def box27679_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram43_run0 0 0 3 4 (181313443953814) false).map Grid.toRows)
private def box27679_3_gram43_left : Option (Grid 12) := box27679_3_gram43_leftRows.map Grid.ofRows
private theorem box27679_3_gram43_left_eq : splitChild? row27679Orientation.signs box27679_3_gram43_run0 0 0 3 4 (181313443953814) false = box27679_3_gram43_left := by decide +kernel

private def box27679_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram43_run0 0 0 3 4 (181313443953814) true).map Grid.toRows)
private def box27679_3_gram43_right : Option (Grid 12) := box27679_3_gram43_rightRows.map Grid.ofRows
private theorem box27679_3_gram43_right_eq : splitChild? row27679Orientation.signs box27679_3_gram43_run0 0 0 3 4 (181313443953814) true = box27679_3_gram43_right := by decide +kernel

private def box27679_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram43_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804350414031))).map Grid.toRows)
private def box27679_3_gram44_run0 : Option (Grid 12) := box27679_3_gram44_run0Rows.map Grid.ofRows
private theorem box27679_3_gram44_run0_eq : (box27679_3_gram43_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804350414031)) = box27679_3_gram44_run0 := by decide +kernel

private theorem box27679_3_gram44_run : box27679_3_gram43_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804350414031) = box27679_3_gram44_run0 :=
  box27679_3_gram44_run0_eq

private def box27679_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram44_run0 0 0 1 7 (-111858096076394) false).map Grid.toRows)
private def box27679_3_gram44_left : Option (Grid 12) := box27679_3_gram44_leftRows.map Grid.ofRows
private theorem box27679_3_gram44_left_eq : splitChild? row27679Orientation.signs box27679_3_gram44_run0 0 0 1 7 (-111858096076394) false = box27679_3_gram44_left := by decide +kernel

private def box27679_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram44_run0 0 0 1 7 (-111858096076394) true).map Grid.toRows)
private def box27679_3_gram44_right : Option (Grid 12) := box27679_3_gram44_rightRows.map Grid.ofRows
private theorem box27679_3_gram44_right_eq : splitChild? row27679Orientation.signs box27679_3_gram44_run0 0 0 1 7 (-111858096076394) true = box27679_3_gram44_right := by decide +kernel

private def box27679_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram44_left.bind (run row27679Orientation.signs 32 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821b490974085a775a375bab540a397b084b79321739073756376325471a821b4903270974075bab7932173703132709740b540a387b08484735471827173417041))).map Grid.toRows)
private def box27679_3_gram45_run0 : Option (Grid 12) := box27679_3_gram45_run0Rows.map Grid.ofRows
private theorem box27679_3_gram45_run0_eq : (box27679_3_gram44_left.bind (run row27679Orientation.signs 32 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821b490974085a775a375bab540a397b084b79321739073756376325471a821b4903270974075bab7932173703132709740b540a387b08484735471827173417041)) = box27679_3_gram45_run0 := by decide +kernel

private def box27679_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram45_run0.bind (run row27679Orientation.signs 32 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821))).map Grid.toRows)
private def box27679_3_gram45_run32 : Option (Grid 12) := box27679_3_gram45_run32Rows.map Grid.ofRows
private theorem box27679_3_gram45_run32_eq : (box27679_3_gram45_run0.bind (run row27679Orientation.signs 32 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821)) = box27679_3_gram45_run32 := by decide +kernel

private def box27679_3_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram45_run32.bind (run row27679Orientation.signs 19 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632))).map Grid.toRows)
private def box27679_3_gram45_run64 : Option (Grid 12) := box27679_3_gram45_run64Rows.map Grid.ofRows
private theorem box27679_3_gram45_run64_eq : (box27679_3_gram45_run32.bind (run row27679Orientation.signs 19 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632)) = box27679_3_gram45_run64 := by decide +kernel

private theorem box27679_3_gram45_run : box27679_3_gram44_left.bind (run row27679Orientation.signs 83 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821b490974085a775a375bab540a397b084b79321739073756376325471a821b4903270974075bab7932173703132709740b540a387b08484735471827173417041) = box27679_3_gram45_run64 :=
  run_from_eq row27679Orientation.signs 32 51 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821b490974085a775a375bab540a397b084b79321739073756376325471a821b4903270974075bab7932173703132709740b540a387b08484735471827173417041 box27679_3_gram45_run0_eq (run_from_eq row27679Orientation.signs 32 19 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821 box27679_3_gram45_run32_eq (box27679_3_gram45_run64_eq))

private def box27679_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram45_run64 0 0 3 4 (173006345620511) false).map Grid.toRows)
private def box27679_3_gram45_left : Option (Grid 12) := box27679_3_gram45_leftRows.map Grid.ofRows
private theorem box27679_3_gram45_left_eq : splitChild? row27679Orientation.signs box27679_3_gram45_run64 0 0 3 4 (173006345620511) false = box27679_3_gram45_left := by decide +kernel

private def box27679_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram45_run64 0 0 3 4 (173006345620511) true).map Grid.toRows)
private def box27679_3_gram45_right : Option (Grid 12) := box27679_3_gram45_rightRows.map Grid.ofRows
private theorem box27679_3_gram45_right_eq : splitChild? row27679Orientation.signs box27679_3_gram45_run64 0 0 3 4 (173006345620511) true = box27679_3_gram45_right := by decide +kernel

private def box27679_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram45_left.bind (run row27679Orientation.signs 32 0xb5a7b5967596b7a5b6a5b584a6737563763295715471b790b4903270974075ba85a76397a375a365b584b084a854a6738473756376539143904380437632a471547170414031a321))).map Grid.toRows)
private def box27679_3_gram46_run0 : Option (Grid 12) := box27679_3_gram46_run0Rows.map Grid.ofRows
private theorem box27679_3_gram46_run0_eq : (box27679_3_gram45_left.bind (run row27679Orientation.signs 32 0xb5a7b5967596b7a5b6a5b584a6737563763295715471b790b4903270974075ba85a76397a375a365b584b084a854a6738473756376539143904380437632a471547170414031a321)) = box27679_3_gram46_run0 := by decide +kernel

private def box27679_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram46_run0.bind (run row27679Orientation.signs 4 0xb5a7b5967596b7a5))).map Grid.toRows)
private def box27679_3_gram46_run32 : Option (Grid 12) := box27679_3_gram46_run32Rows.map Grid.ofRows
private theorem box27679_3_gram46_run32_eq : (box27679_3_gram46_run0.bind (run row27679Orientation.signs 4 0xb5a7b5967596b7a5)) = box27679_3_gram46_run32 := by decide +kernel

private theorem box27679_3_gram46_run : box27679_3_gram45_left.bind (run row27679Orientation.signs 36 0xb5a7b5967596b7a5b6a5b584a6737563763295715471b790b4903270974075ba85a76397a375a365b584b084a854a6738473756376539143904380437632a471547170414031a321) = box27679_3_gram46_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0xb5a7b5967596b7a5b6a5b584a6737563763295715471b790b4903270974075ba85a76397a375a365b584b084a854a6738473756376539143904380437632a471547170414031a321 box27679_3_gram46_run0_eq (box27679_3_gram46_run32_eq)

def box27679_3_gram46 : Tree 12 := .close 36 0xb5a7b5967596b7a5b6a5b584a6737563763295715471b790b4903270974075ba85a76397a375a365b584b084a854a6738473756376539143904380437632a471547170414031a321
private theorem box27679_3_gram46_checked : box27679_3_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram46_run (by decide +kernel)

private def box27679_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram45_right.bind (run row27679Orientation.signs 14 0x73525371327075bab5a75296b7a5b584b79384739273974395717341))).map Grid.toRows)
private def box27679_3_gram47_run0 : Option (Grid 12) := box27679_3_gram47_run0Rows.map Grid.ofRows
private theorem box27679_3_gram47_run0_eq : (box27679_3_gram45_right.bind (run row27679Orientation.signs 14 0x73525371327075bab5a75296b7a5b584b79384739273974395717341)) = box27679_3_gram47_run0 := by decide +kernel

private theorem box27679_3_gram47_run : box27679_3_gram45_right.bind (run row27679Orientation.signs 14 0x73525371327075bab5a75296b7a5b584b79384739273974395717341) = box27679_3_gram47_run0 :=
  box27679_3_gram47_run0_eq

def box27679_3_gram47 : Tree 12 := .close 14 0x73525371327075bab5a75296b7a5b584b79384739273974395717341
private theorem box27679_3_gram47_checked : box27679_3_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram47_run (by decide +kernel)

def box27679_3_gram45 : Tree 12 := .split 83 0x75ba85a76397a175b584a374a854756376537632a471547175ba85a76397a175756376537632b54075ba6397547153715041b54075bab584765376325471504175ba85b45471b54075ba85a76397b584b08454715041b49075ba85a7b584b084b7935471a821b490974085a775a375bab540a397b084b79321739073756376325471a821b4903270974075bab7932173703132709740b540a387b08484735471827173417041 3 4 (173006345620511) box27679_3_gram46 box27679_3_gram47
private theorem box27679_3_gram45_checked : box27679_3_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram45_run box27679_3_gram45_left_eq box27679_3_gram45_right_eq box27679_3_gram46_checked box27679_3_gram47_checked

private def box27679_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram44_right.bind (run row27679Orientation.signs 10 0x7632547132707563763270313270a38773417041))).map Grid.toRows)
private def box27679_3_gram48_run0 : Option (Grid 12) := box27679_3_gram48_run0Rows.map Grid.ofRows
private theorem box27679_3_gram48_run0_eq : (box27679_3_gram44_right.bind (run row27679Orientation.signs 10 0x7632547132707563763270313270a38773417041)) = box27679_3_gram48_run0 := by decide +kernel

private theorem box27679_3_gram48_run : box27679_3_gram44_right.bind (run row27679Orientation.signs 10 0x7632547132707563763270313270a38773417041) = box27679_3_gram48_run0 :=
  box27679_3_gram48_run0_eq

private def box27679_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram48_run0 0 0 3 4 (173006345620511) false).map Grid.toRows)
private def box27679_3_gram48_left : Option (Grid 12) := box27679_3_gram48_leftRows.map Grid.ofRows
private theorem box27679_3_gram48_left_eq : splitChild? row27679Orientation.signs box27679_3_gram48_run0 0 0 3 4 (173006345620511) false = box27679_3_gram48_left := by decide +kernel

private def box27679_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram48_run0 0 0 3 4 (173006345620511) true).map Grid.toRows)
private def box27679_3_gram48_right : Option (Grid 12) := box27679_3_gram48_rightRows.map Grid.ofRows
private theorem box27679_3_gram48_right_eq : splitChild? row27679Orientation.signs box27679_3_gram48_run0 0 0 3 4 (173006345620511) true = box27679_3_gram48_right := by decide +kernel

private def box27679_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram48_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571b790b490b1909270b74075baa897a3976397b084756352637632847197419831b790b490327097409140b084b193819384739843b54391439043804370414031))).map Grid.toRows)
private def box27679_3_gram49_run0 : Option (Grid 12) := box27679_3_gram49_run0Rows.map Grid.ofRows
private theorem box27679_3_gram49_run0_eq : (box27679_3_gram48_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571b790b490b1909270b74075baa897a3976397b084756352637632847197419831b790b490327097409140b084b193819384739843b54391439043804370414031)) = box27679_3_gram49_run0 := by decide +kernel

private def box27679_3_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram49_run0.bind (run row27679Orientation.signs 17 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571))).map Grid.toRows)
private def box27679_3_gram49_run32 : Option (Grid 12) := box27679_3_gram49_run32Rows.map Grid.ofRows
private theorem box27679_3_gram49_run32_eq : (box27679_3_gram49_run0.bind (run row27679Orientation.signs 17 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571)) = box27679_3_gram49_run32 := by decide +kernel

private theorem box27679_3_gram49_run : box27679_3_gram48_left.bind (run row27679Orientation.signs 49 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571b790b490b1909270b74075baa897a3976397b084756352637632847197419831b790b490327097409140b084b193819384739843b54391439043804370414031) = box27679_3_gram49_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571b790b490b1909270b74075baa897a3976397b084756352637632847197419831b790b490327097409140b084b193819384739843b54391439043804370414031 box27679_3_gram49_run0_eq (box27679_3_gram49_run32_eq)

def box27679_3_gram49 : Tree 12 := .close 49 0x7352537175bab5a775965296b7a5b58495718571547175ba85a775a375637632b571b790b490b1909270b74075baa897a3976397b084756352637632847197419831b790b490327097409140b084b193819384739843b54391439043804370414031
private theorem box27679_3_gram49_checked : box27679_3_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram49_run (by decide +kernel)

private def box27679_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram48_right.bind (run row27679Orientation.signs 32 0xb097b7a59765b5847563765376329571857154715371b490327075ba6397b08475637632b5717031b790b490b1903270b7409740b540b184b084b1938193847375639843914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram50_run0 : Option (Grid 12) := box27679_3_gram50_run0Rows.map Grid.ofRows
private theorem box27679_3_gram50_run0_eq : (box27679_3_gram48_right.bind (run row27679Orientation.signs 32 0xb097b7a59765b5847563765376329571857154715371b490327075ba6397b08475637632b5717031b790b490b1903270b7409740b540b184b084b1938193847375639843914390438043734170414031)) = box27679_3_gram50_run0 := by decide +kernel

private def box27679_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram50_run0.bind (run row27679Orientation.signs 8 0xb097b7a59765b5847563765376329571))).map Grid.toRows)
private def box27679_3_gram50_run32 : Option (Grid 12) := box27679_3_gram50_run32Rows.map Grid.ofRows
private theorem box27679_3_gram50_run32_eq : (box27679_3_gram50_run0.bind (run row27679Orientation.signs 8 0xb097b7a59765b5847563765376329571)) = box27679_3_gram50_run32 := by decide +kernel

private theorem box27679_3_gram50_run : box27679_3_gram48_right.bind (run row27679Orientation.signs 40 0xb097b7a59765b5847563765376329571857154715371b490327075ba6397b08475637632b5717031b790b490b1903270b7409740b540b184b084b1938193847375639843914390438043734170414031) = box27679_3_gram50_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0xb097b7a59765b5847563765376329571857154715371b490327075ba6397b08475637632b5717031b790b490b1903270b7409740b540b184b084b1938193847375639843914390438043734170414031 box27679_3_gram50_run0_eq (box27679_3_gram50_run32_eq)

def box27679_3_gram50 : Tree 12 := .close 40 0xb097b7a59765b5847563765376329571857154715371b490327075ba6397b08475637632b5717031b790b490b1903270b7409740b540b184b084b1938193847375639843914390438043734170414031
private theorem box27679_3_gram50_checked : box27679_3_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram50_run (by decide +kernel)

def box27679_3_gram48 : Tree 12 := .split 10 0x7632547132707563763270313270a38773417041 3 4 (173006345620511) box27679_3_gram49 box27679_3_gram50
private theorem box27679_3_gram48_checked : box27679_3_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram48_run box27679_3_gram48_left_eq box27679_3_gram48_right_eq box27679_3_gram49_checked box27679_3_gram50_checked

def box27679_3_gram44 : Tree 12 := .split 7 0xb490b08391439043804350414031 1 7 (-111858096076394) box27679_3_gram45 box27679_3_gram48
private theorem box27679_3_gram44_checked : box27679_3_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram44_run box27679_3_gram44_left_eq box27679_3_gram44_right_eq box27679_3_gram45_checked box27679_3_gram48_checked

private def box27679_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram43_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_3_gram51_run0 : Option (Grid 12) := box27679_3_gram51_run0Rows.map Grid.ofRows
private theorem box27679_3_gram51_run0_eq : (box27679_3_gram43_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_3_gram51_run0 := by decide +kernel

private theorem box27679_3_gram51_run : box27679_3_gram43_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_3_gram51_run0 :=
  box27679_3_gram51_run0_eq

def box27679_3_gram51 : Tree 12 := .close 1 0x7043
private theorem box27679_3_gram51_checked : box27679_3_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram51_run (by decide +kernel)

def box27679_3_gram43 : Tree 12 := .split 1 0x5471 3 4 (181313443953814) box27679_3_gram44 box27679_3_gram51
private theorem box27679_3_gram43_checked : box27679_3_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram43_run box27679_3_gram43_left_eq box27679_3_gram43_right_eq box27679_3_gram44_checked box27679_3_gram51_checked

def box27679_3_gram39 : Tree 12 := .split 1 0xb384 1 7 (-122416966178589) box27679_3_gram40 box27679_3_gram43
theorem box27679_3_gram39_checked : box27679_3_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram39_run box27679_3_gram39_left_eq box27679_3_gram39_right_eq box27679_3_gram40_checked box27679_3_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
