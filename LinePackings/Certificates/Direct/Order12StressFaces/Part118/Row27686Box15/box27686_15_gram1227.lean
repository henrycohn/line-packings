module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1217_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_15_gram1227_run0 : Option (Grid 12) := box27686_15_gram1227_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1227_run0_eq : (box27686_15_gram1217_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_15_gram1227_run0 := by decide +kernel

private theorem box27686_15_gram1227_run : box27686_15_gram1217_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_15_gram1227_run0 :=
  box27686_15_gram1227_run0_eq

private def box27686_15_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1227_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1227_left : Option (Grid 12) := box27686_15_gram1227_leftRows.map Grid.ofRows
private theorem box27686_15_gram1227_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1227_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1227_left := by decide +kernel

private def box27686_15_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1227_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1227_right : Option (Grid 12) := box27686_15_gram1227_rightRows.map Grid.ofRows
private theorem box27686_15_gram1227_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1227_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1227_right := by decide +kernel

private def box27686_15_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1227_left.bind (run row27686Orientation.signs 20 0x81939843847187a181939840849384a0807398719731403184a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1228_run0 : Option (Grid 12) := box27686_15_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1228_run0_eq : (box27686_15_gram1227_left.bind (run row27686Orientation.signs 20 0x81939843847187a181939840849384a0807398719731403184a787a3a0739143a471a37143717031)) = box27686_15_gram1228_run0 := by decide +kernel

private theorem box27686_15_gram1228_run : box27686_15_gram1227_left.bind (run row27686Orientation.signs 20 0x81939843847187a181939840849384a0807398719731403184a787a3a0739143a471a37143717031) = box27686_15_gram1228_run0 :=
  box27686_15_gram1228_run0_eq

private def box27686_15_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1228_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1228_left : Option (Grid 12) := box27686_15_gram1228_leftRows.map Grid.ofRows
private theorem box27686_15_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1228_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1228_left := by decide +kernel

private def box27686_15_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1228_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1228_right : Option (Grid 12) := box27686_15_gram1228_rightRows.map Grid.ofRows
private theorem box27686_15_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1228_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1228_right := by decide +kernel

private def box27686_15_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1228_left.bind (run row27686Orientation.signs 16 0x917397819871973191749783817387a18193917398409174978387a184a1a471))).map Grid.toRows)
private def box27686_15_gram1229_run0 : Option (Grid 12) := box27686_15_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1229_run0_eq : (box27686_15_gram1228_left.bind (run row27686Orientation.signs 16 0x917397819871973191749783817387a18193917398409174978387a184a1a471)) = box27686_15_gram1229_run0 := by decide +kernel

private theorem box27686_15_gram1229_run : box27686_15_gram1228_left.bind (run row27686Orientation.signs 16 0x917397819871973191749783817387a18193917398409174978387a184a1a471) = box27686_15_gram1229_run0 :=
  box27686_15_gram1229_run0_eq

def box27686_15_gram1229 : Tree 12 := .close 16 0x917397819871973191749783817387a18193917398409174978387a184a1a471
private theorem box27686_15_gram1229_checked : box27686_15_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1228_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1229_run (by decide +kernel)

private def box27686_15_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1228_right.bind (run row27686Orientation.signs 18 0x9783874184a0807387a1a051503184938193914353714031a940984043a775a1a471a371))).map Grid.toRows)
private def box27686_15_gram1230_run0 : Option (Grid 12) := box27686_15_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1230_run0_eq : (box27686_15_gram1228_right.bind (run row27686Orientation.signs 18 0x9783874184a0807387a1a051503184938193914353714031a940984043a775a1a471a371)) = box27686_15_gram1230_run0 := by decide +kernel

private theorem box27686_15_gram1230_run : box27686_15_gram1228_right.bind (run row27686Orientation.signs 18 0x9783874184a0807387a1a051503184938193914353714031a940984043a775a1a471a371) = box27686_15_gram1230_run0 :=
  box27686_15_gram1230_run0_eq

private def box27686_15_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1230_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram1230_left : Option (Grid 12) := box27686_15_gram1230_leftRows.map Grid.ofRows
private theorem box27686_15_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1230_run0 0 0 3 7 (81250885017276) false = box27686_15_gram1230_left := by decide +kernel

private def box27686_15_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1230_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram1230_right : Option (Grid 12) := box27686_15_gram1230_rightRows.map Grid.ofRows
private theorem box27686_15_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1230_run0 0 0 3 7 (81250885017276) true = box27686_15_gram1230_right := by decide +kernel

private def box27686_15_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1230_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273917387a1b7819840b398b1849174b793849381939783b18321738073914387a1874184a032709840b39843a798a384938193a983807391439043a37143717031))).map Grid.toRows)
private def box27686_15_gram1231_run0 : Option (Grid 12) := box27686_15_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1231_run0_eq : (box27686_15_gram1230_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273917387a1b7819840b398b1849174b793849381939783b18321738073914387a1874184a032709840b39843a798a384938193a983807391439043a37143717031)) = box27686_15_gram1231_run0 := by decide +kernel

private def box27686_15_gram1231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1231_run0.bind (run row27686Orientation.signs 22 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273))).map Grid.toRows)
private def box27686_15_gram1231_run32 : Option (Grid 12) := box27686_15_gram1231_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1231_run32_eq : (box27686_15_gram1231_run0.bind (run row27686Orientation.signs 22 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273)) = box27686_15_gram1231_run32 := by decide +kernel

private theorem box27686_15_gram1231_run : box27686_15_gram1230_left.bind (run row27686Orientation.signs 54 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273917387a1b7819840b398b1849174b793849381939783b18321738073914387a1874184a032709840b39843a798a384938193a983807391439043a37143717031) = box27686_15_gram1231_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273917387a1b7819840b398b1849174b793849381939783b18321738073914387a1874184a032709840b39843a798a384938193a983807391439043a37143717031 box27686_15_gram1231_run0_eq (box27686_15_gram1231_run32_eq)

def box27686_15_gram1231 : Tree 12 := .close 54 0x97b5b7959783b753b56287a1b781b281b571957187419731b19882a79174b2a381939783b183a27382735273917387a1b7819840b398b1849174b793849381939783b18321738073914387a1874184a032709840b39843a798a384938193a983807391439043a37143717031
private theorem box27686_15_gram1231_checked : box27686_15_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1230_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1231_run (by decide +kernel)

private def box27686_15_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1230_right.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a94098409740b398849381939783a27352732173807398439143904387a1a05187415031403184a0327043a732a7849381939173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_15_gram1232_run0 : Option (Grid 12) := box27686_15_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1232_run0_eq : (box27686_15_gram1230_right.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a94098409740b398849381939783a27352732173807398439143904387a1a05187415031403184a0327043a732a7849381939173a07380739143a371537143717031)) = box27686_15_gram1232_run0 := by decide +kernel

private def box27686_15_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1232_run0.bind (run row27686Orientation.signs 28 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a940))).map Grid.toRows)
private def box27686_15_gram1232_run32 : Option (Grid 12) := box27686_15_gram1232_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1232_run32_eq : (box27686_15_gram1232_run0.bind (run row27686Orientation.signs 28 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a940)) = box27686_15_gram1232_run32 := by decide +kernel

private theorem box27686_15_gram1232_run : box27686_15_gram1230_right.bind (run row27686Orientation.signs 60 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a94098409740b398849381939783a27352732173807398439143904387a1a05187415031403184a0327043a732a7849381939173a07380739143a371537143717031) = box27686_15_gram1232_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a94098409740b398849381939783a27352732173807398439143904387a1a05187415031403184a0327043a732a7849381939173a07380739143a371537143717031 box27686_15_gram1232_run0_eq (box27686_15_gram1232_run32_eq)

def box27686_15_gram1232 : Tree 12 := .close 60 0x97b5b7959783b753b562b781b281b57195718741973184a0b19882a7b1849174b7939783b18382738073b79287a1874184a092a0a980a94098409740b398849381939783a27352732173807398439143904387a1a05187415031403184a0327043a732a7849381939173a07380739143a371537143717031
private theorem box27686_15_gram1232_checked : box27686_15_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1230_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1232_run (by decide +kernel)

def box27686_15_gram1230 : Tree 12 := .split 18 0x9783874184a0807387a1a051503184938193914353714031a940984043a775a1a471a371 3 7 (81250885017276) box27686_15_gram1231 box27686_15_gram1232
private theorem box27686_15_gram1230_checked : box27686_15_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1228_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1230_run box27686_15_gram1230_left_eq box27686_15_gram1230_right_eq box27686_15_gram1231_checked box27686_15_gram1232_checked

def box27686_15_gram1228 : Tree 12 := .split 20 0x81939843847187a181939840849384a0807398719731403184a787a3a0739143a471a37143717031 1 10 (125781897624851) box27686_15_gram1229 box27686_15_gram1230
private theorem box27686_15_gram1228_checked : box27686_15_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1228_run box27686_15_gram1228_left_eq box27686_15_gram1228_right_eq box27686_15_gram1229_checked box27686_15_gram1230_checked

private def box27686_15_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1227_right.bind (run row27686Orientation.signs 22 0x84a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1233_run0 : Option (Grid 12) := box27686_15_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1233_run0_eq : (box27686_15_gram1227_right.bind (run row27686Orientation.signs 22 0x84a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031)) = box27686_15_gram1233_run0 := by decide +kernel

private theorem box27686_15_gram1233_run : box27686_15_gram1227_right.bind (run row27686Orientation.signs 22 0x84a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031) = box27686_15_gram1233_run0 :=
  box27686_15_gram1233_run0_eq

private def box27686_15_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1233_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram1233_left : Option (Grid 12) := box27686_15_gram1233_leftRows.map Grid.ofRows
private theorem box27686_15_gram1233_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1233_run0 0 0 1 10 (125781897624851) false = box27686_15_gram1233_left := by decide +kernel

private def box27686_15_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1233_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram1233_right : Option (Grid 12) := box27686_15_gram1233_rightRows.map Grid.ofRows
private theorem box27686_15_gram1233_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1233_run0 0 0 1 10 (125781897624851) true = box27686_15_gram1233_right := by decide +kernel

private def box27686_15_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1233_left.bind (run row27686Orientation.signs 32 0x819376929731984091749783807387a181939174978387a181939174978387a1819392a0a9409174978387a1a0515031819391435371984043a7a983a273807387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1234_run0 : Option (Grid 12) := box27686_15_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1234_run0_eq : (box27686_15_gram1233_left.bind (run row27686Orientation.signs 32 0x819376929731984091749783807387a181939174978387a181939174978387a1819392a0a9409174978387a1a0515031819391435371984043a7a983a273807387a175a1a471a371)) = box27686_15_gram1234_run0 := by decide +kernel

private def box27686_15_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1234_run0.bind (run row27686Orientation.signs 4 0x8193769297319840))).map Grid.toRows)
private def box27686_15_gram1234_run32 : Option (Grid 12) := box27686_15_gram1234_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1234_run32_eq : (box27686_15_gram1234_run0.bind (run row27686Orientation.signs 4 0x8193769297319840)) = box27686_15_gram1234_run32 := by decide +kernel

private theorem box27686_15_gram1234_run : box27686_15_gram1233_left.bind (run row27686Orientation.signs 36 0x819376929731984091749783807387a181939174978387a181939174978387a1819392a0a9409174978387a1a0515031819391435371984043a7a983a273807387a175a1a471a371) = box27686_15_gram1234_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x819376929731984091749783807387a181939174978387a181939174978387a1819392a0a9409174978387a1a0515031819391435371984043a7a983a273807387a175a1a471a371 box27686_15_gram1234_run0_eq (box27686_15_gram1234_run32_eq)

private def box27686_15_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1234_run32 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram1234_left : Option (Grid 12) := box27686_15_gram1234_leftRows.map Grid.ofRows
private theorem box27686_15_gram1234_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1234_run32 0 0 3 7 (81250885017276) false = box27686_15_gram1234_left := by decide +kernel

private def box27686_15_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1234_run32 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram1234_right : Option (Grid 12) := box27686_15_gram1234_rightRows.map Grid.ofRows
private theorem box27686_15_gram1234_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1234_run32 0 0 3 7 (81250885017276) true = box27686_15_gram1234_right := by decide +kernel

private def box27686_15_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1234_left.bind (run row27686Orientation.signs 32 0x409898b696758675807387a1967195718571847197318621762161a5917481939783827391732173a6537692635287a1403192a03270819397835273914390436372a0725371437170313270))).map Grid.toRows)
private def box27686_15_gram1235_run0 : Option (Grid 12) := box27686_15_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1235_run0_eq : (box27686_15_gram1234_left.bind (run row27686Orientation.signs 32 0x409898b696758675807387a1967195718571847197318621762161a5917481939783827391732173a6537692635287a1403192a03270819397835273914390436372a0725371437170313270)) = box27686_15_gram1235_run0 := by decide +kernel

private def box27686_15_gram1235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1235_run0.bind (run row27686Orientation.signs 6 0x409898b696758675807387a1))).map Grid.toRows)
private def box27686_15_gram1235_run32 : Option (Grid 12) := box27686_15_gram1235_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1235_run32_eq : (box27686_15_gram1235_run0.bind (run row27686Orientation.signs 6 0x409898b696758675807387a1)) = box27686_15_gram1235_run32 := by decide +kernel

private theorem box27686_15_gram1235_run : box27686_15_gram1234_left.bind (run row27686Orientation.signs 38 0x409898b696758675807387a1967195718571847197318621762161a5917481939783827391732173a6537692635287a1403192a03270819397835273914390436372a0725371437170313270) = box27686_15_gram1235_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b696758675807387a1967195718571847197318621762161a5917481939783827391732173a6537692635287a1403192a03270819397835273914390436372a0725371437170313270 box27686_15_gram1235_run0_eq (box27686_15_gram1235_run32_eq)

def box27686_15_gram1235 : Tree 12 := .close 38 0x409898b696758675807387a1967195718571847197318621762161a5917481939783827391732173a6537692635287a1403192a03270819397835273914390436372a0725371437170313270
private theorem box27686_15_gram1235_checked : box27686_15_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1234_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1235_run (by decide +kernel)

private def box27686_15_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1234_right.bind (run row27686Orientation.signs 32 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a0637098409174849381939783a273527391732173807376929672637287a197319031403184a092a03270a94043a791748193a98397839173a0738073a072607287a1a371637153717031))).map Grid.toRows)
private def box27686_15_gram1236_run0 : Option (Grid 12) := box27686_15_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1236_run0_eq : (box27686_15_gram1234_right.bind (run row27686Orientation.signs 32 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a0637098409174849381939783a273527391732173807376929672637287a197319031403184a092a03270a94043a791748193a98397839173a0738073a072607287a1a371637153717031)) = box27686_15_gram1236_run0 := by decide +kernel

private def box27686_15_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1236_run0.bind (run row27686Orientation.signs 32 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a063709840917484938193))).map Grid.toRows)
private def box27686_15_gram1236_run32 : Option (Grid 12) := box27686_15_gram1236_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1236_run32_eq : (box27686_15_gram1236_run0.bind (run row27686Orientation.signs 32 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a063709840917484938193)) = box27686_15_gram1236_run32 := by decide +kernel

private theorem box27686_15_gram1236_run : box27686_15_gram1234_right.bind (run row27686Orientation.signs 64 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a0637098409174849381939783a273527391732173807376929672637287a197319031403184a092a03270a94043a791748193a98397839173a0738073a072607287a1a371637153717031) = box27686_15_gram1236_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a0637098409174849381939783a273527391732173807376929672637287a197319031403184a092a03270a94043a791748193a98397839173a0738073a072607287a1a371637153717031 box27686_15_gram1236_run0_eq (box27686_15_gram1236_run32_eq)

def box27686_15_gram1236 : Tree 12 := .close 64 0x218686756175826581938573827387a185718621762186b996b861a5917481939783867382739173a65376929672635287a1973192a0637098409174849381939783a273527391732173807376929672637287a197319031403184a092a03270a94043a791748193a98397839173a0738073a072607287a1a371637153717031
private theorem box27686_15_gram1236_checked : box27686_15_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1234_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1236_run (by decide +kernel)

def box27686_15_gram1234 : Tree 12 := .split 36 0x819376929731984091749783807387a181939174978387a181939174978387a1819392a0a9409174978387a1a0515031819391435371984043a7a983a273807387a175a1a471a371 3 7 (81250885017276) box27686_15_gram1235 box27686_15_gram1236
private theorem box27686_15_gram1234_checked : box27686_15_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1233_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1234_run box27686_15_gram1234_left_eq box27686_15_gram1234_right_eq box27686_15_gram1235_checked box27686_15_gram1236_checked

private def box27686_15_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1233_right.bind (run row27686Orientation.signs 22 0x98407692847192a0a940978387a1a0519731503181939143904353714031984043a7a983a27375a1a471a371))).map Grid.toRows)
private def box27686_15_gram1237_run0 : Option (Grid 12) := box27686_15_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1237_run0_eq : (box27686_15_gram1233_right.bind (run row27686Orientation.signs 22 0x98407692847192a0a940978387a1a0519731503181939143904353714031984043a7a983a27375a1a471a371)) = box27686_15_gram1237_run0 := by decide +kernel

private theorem box27686_15_gram1237_run : box27686_15_gram1233_right.bind (run row27686Orientation.signs 22 0x98407692847192a0a940978387a1a0519731503181939143904353714031984043a7a983a27375a1a471a371) = box27686_15_gram1237_run0 :=
  box27686_15_gram1237_run0_eq

private def box27686_15_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1237_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram1237_left : Option (Grid 12) := box27686_15_gram1237_leftRows.map Grid.ofRows
private theorem box27686_15_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1237_run0 0 0 3 7 (81250885017276) false = box27686_15_gram1237_left := by decide +kernel

private def box27686_15_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1237_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram1237_right : Option (Grid 12) := box27686_15_gram1237_rightRows.map Grid.ofRows
private theorem box27686_15_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1237_run0 0 0 3 7 (81250885017276) true = box27686_15_gram1237_right := by decide +kernel

private def box27686_15_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1237_left.bind (run row27686Orientation.signs 32 0x96b898b69675978396719571973186217621984082a721a761a5a273827321738073a65391437692635287a1403192a03270a94043a781935273914390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1238_run0 : Option (Grid 12) := box27686_15_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1238_run0_eq : (box27686_15_gram1237_left.bind (run row27686Orientation.signs 32 0x96b898b69675978396719571973186217621984082a721a761a5a273827321738073a65391437692635287a1403192a03270a94043a781935273914390436372a072a3715371437170313270)) = box27686_15_gram1238_run0 := by decide +kernel

private def box27686_15_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1238_run0.bind (run row27686Orientation.signs 6 0x96b898b69675978396719571))).map Grid.toRows)
private def box27686_15_gram1238_run32 : Option (Grid 12) := box27686_15_gram1238_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1238_run32_eq : (box27686_15_gram1238_run0.bind (run row27686Orientation.signs 6 0x96b898b69675978396719571)) = box27686_15_gram1238_run32 := by decide +kernel

private theorem box27686_15_gram1238_run : box27686_15_gram1237_left.bind (run row27686Orientation.signs 38 0x96b898b69675978396719571973186217621984082a721a761a5a273827321738073a65391437692635287a1403192a03270a94043a781935273914390436372a072a3715371437170313270) = box27686_15_gram1238_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b69675978396719571973186217621984082a721a761a5a273827321738073a65391437692635287a1403192a03270a94043a781935273914390436372a072a3715371437170313270 box27686_15_gram1238_run0_eq (box27686_15_gram1238_run32_eq)

def box27686_15_gram1238 : Tree 12 := .close 38 0x96b898b69675978396719571973186217621984082a721a761a5a273827321738073a65391437692635287a1403192a03270a94043a781935273914390436372a072a3715371437170313270
private theorem box27686_15_gram1238_checked : box27686_15_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1237_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1238_run (by decide +kernel)

private def box27686_15_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1237_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637595719731862176219840213021a761a58193a27382738073a65391437692635292a0327043a732a7a9839783a2735273a0736372a072a371537170313270))).map Grid.toRows)
private def box27686_15_gram1239_run0 : Option (Grid 12) := box27686_15_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1239_run0_eq : (box27686_15_gram1237_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637595719731862176219840213021a761a58193a27382738073a65391437692635292a0327043a732a7a9839783a2735273a0736372a072a371537170313270)) = box27686_15_gram1239_run0 := by decide +kernel

private def box27686_15_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1239_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_15_gram1239_run32 : Option (Grid 12) := box27686_15_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1239_run32_eq : (box27686_15_gram1239_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_15_gram1239_run32 := by decide +kernel

private theorem box27686_15_gram1239_run : box27686_15_gram1237_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b69675637595719731862176219840213021a761a58193a27382738073a65391437692635292a0327043a732a7a9839783a2735273a0736372a072a371537170313270) = box27686_15_gram1239_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69675637595719731862176219840213021a761a58193a27382738073a65391437692635292a0327043a732a7a9839783a2735273a0736372a072a371537170313270 box27686_15_gram1239_run0_eq (box27686_15_gram1239_run32_eq)

def box27686_15_gram1239 : Tree 12 := .close 37 0x63b996b8b39898b69675637595719731862176219840213021a761a58193a27382738073a65391437692635292a0327043a732a7a9839783a2735273a0736372a072a371537170313270
private theorem box27686_15_gram1239_checked : box27686_15_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1237_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1239_run (by decide +kernel)

def box27686_15_gram1237 : Tree 12 := .split 22 0x98407692847192a0a940978387a1a0519731503181939143904353714031984043a7a983a27375a1a471a371 3 7 (81250885017276) box27686_15_gram1238 box27686_15_gram1239
private theorem box27686_15_gram1237_checked : box27686_15_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1233_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1237_run box27686_15_gram1237_left_eq box27686_15_gram1237_right_eq box27686_15_gram1238_checked box27686_15_gram1239_checked

def box27686_15_gram1233 : Tree 12 := .split 22 0x84a0807387a1849381939840849384a09840807391434031327084a743a787a3a073a072a471a37143717031 1 10 (125781897624851) box27686_15_gram1234 box27686_15_gram1237
private theorem box27686_15_gram1233_checked : box27686_15_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1227_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1233_run box27686_15_gram1233_left_eq box27686_15_gram1233_right_eq box27686_15_gram1234_checked box27686_15_gram1237_checked

def box27686_15_gram1227 : Tree 12 := .split 4 0xa051923050737031 1 7 (-56386349537031) box27686_15_gram1228 box27686_15_gram1233
theorem box27686_15_gram1227_checked : box27686_15_gram1227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1217_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1227_run box27686_15_gram1227_left_eq box27686_15_gram1227_right_eq box27686_15_gram1228_checked box27686_15_gram1233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
