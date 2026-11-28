module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram37_right.bind (run row27688Orientation.signs 6 0x4375547175a3a387a0877031))).map Grid.toRows)
private def box27688_13_gram57_run0 : Option (Grid 12) := box27688_13_gram57_run0Rows.map Grid.ofRows
private theorem box27688_13_gram57_run0_eq : (box27688_13_gram37_right.bind (run row27688Orientation.signs 6 0x4375547175a3a387a0877031)) = box27688_13_gram57_run0 := by decide +kernel

private theorem box27688_13_gram57_run : box27688_13_gram37_right.bind (run row27688Orientation.signs 6 0x4375547175a3a387a0877031) = box27688_13_gram57_run0 :=
  box27688_13_gram57_run0_eq

private def box27688_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram57_run0 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27688_13_gram57_left : Option (Grid 12) := box27688_13_gram57_leftRows.map Grid.ofRows
private theorem box27688_13_gram57_left_eq : splitChild? row27688Orientation.signs box27688_13_gram57_run0 0 0 1 7 (-82387224324217) false = box27688_13_gram57_left := by decide +kernel

private def box27688_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram57_run0 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27688_13_gram57_right : Option (Grid 12) := box27688_13_gram57_rightRows.map Grid.ofRows
private theorem box27688_13_gram57_right_eq : splitChild? row27688Orientation.signs box27688_13_gram57_run0 0 0 1 7 (-82387224324217) true = box27688_13_gram57_right := by decide +kernel

private theorem box27688_13_gram58_run : box27688_13_gram57_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram57_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram57_left

private def box27688_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram57_left 0 0 3 7 (55966771851372) false).map Grid.toRows)
private def box27688_13_gram58_left : Option (Grid 12) := box27688_13_gram58_leftRows.map Grid.ofRows
private theorem box27688_13_gram58_left_eq : splitChild? row27688Orientation.signs box27688_13_gram57_left 0 0 3 7 (55966771851372) false = box27688_13_gram58_left := by decide +kernel

private def box27688_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram57_left 0 0 3 7 (55966771851372) true).map Grid.toRows)
private def box27688_13_gram58_right : Option (Grid 12) := box27688_13_gram58_rightRows.map Grid.ofRows
private theorem box27688_13_gram58_right_eq : splitChild? row27688Orientation.signs box27688_13_gram57_left 0 0 3 7 (55966771851372) true = box27688_13_gram58_right := by decide +kernel

private def box27688_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram58_left.bind (run row27688Orientation.signs 7 0x4031b3a9a387b3a5a973b5734371))).map Grid.toRows)
private def box27688_13_gram59_run0 : Option (Grid 12) := box27688_13_gram59_run0Rows.map Grid.ofRows
private theorem box27688_13_gram59_run0_eq : (box27688_13_gram58_left.bind (run row27688Orientation.signs 7 0x4031b3a9a387b3a5a973b5734371)) = box27688_13_gram59_run0 := by decide +kernel

private theorem box27688_13_gram59_run : box27688_13_gram58_left.bind (run row27688Orientation.signs 7 0x4031b3a9a387b3a5a973b5734371) = box27688_13_gram59_run0 :=
  box27688_13_gram59_run0_eq

private def box27688_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram59_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27688_13_gram59_left : Option (Grid 12) := box27688_13_gram59_leftRows.map Grid.ofRows
private theorem box27688_13_gram59_left_eq : splitChild? row27688Orientation.signs box27688_13_gram59_run0 0 0 1 7 (-87857717546406) false = box27688_13_gram59_left := by decide +kernel

private def box27688_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram59_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27688_13_gram59_right : Option (Grid 12) := box27688_13_gram59_rightRows.map Grid.ofRows
private theorem box27688_13_gram59_right_eq : splitChild? row27688Orientation.signs box27688_13_gram59_run0 0 0 1 7 (-87857717546406) true = box27688_13_gram59_right := by decide +kernel

private def box27688_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram59_left.bind (run row27688Orientation.signs 18 0x7532325152b675a3b573b273b397b3a55273217353713270974075a39043537143717031))).map Grid.toRows)
private def box27688_13_gram60_run0 : Option (Grid 12) := box27688_13_gram60_run0Rows.map Grid.ofRows
private theorem box27688_13_gram60_run0_eq : (box27688_13_gram59_left.bind (run row27688Orientation.signs 18 0x7532325152b675a3b573b273b397b3a55273217353713270974075a39043537143717031)) = box27688_13_gram60_run0 := by decide +kernel

private theorem box27688_13_gram60_run : box27688_13_gram59_left.bind (run row27688Orientation.signs 18 0x7532325152b675a3b573b273b397b3a55273217353713270974075a39043537143717031) = box27688_13_gram60_run0 :=
  box27688_13_gram60_run0_eq

def box27688_13_gram60 : Tree 12 := .close 18 0x7532325152b675a3b573b273b397b3a55273217353713270974075a39043537143717031
private theorem box27688_13_gram60_checked : box27688_13_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram60_run (by decide +kernel)

private def box27688_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram59_right.bind (run row27688Orientation.signs 32 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352b571a940974096b7b39752b6b3a5a67575a3b193b27352736372b571a4715371403132a032709740b3a5b1a575a3b193a173a073914390436371537143717031))).map Grid.toRows)
private def box27688_13_gram61_run0 : Option (Grid 12) := box27688_13_gram61_run0Rows.map Grid.ofRows
private theorem box27688_13_gram61_run0_eq : (box27688_13_gram59_right.bind (run row27688Orientation.signs 32 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352b571a940974096b7b39752b6b3a5a67575a3b193b27352736372b571a4715371403132a032709740b3a5b1a575a3b193a173a073914390436371537143717031)) = box27688_13_gram61_run0 := by decide +kernel

private def box27688_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram61_run0.bind (run row27688Orientation.signs 14 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352))).map Grid.toRows)
private def box27688_13_gram61_run32 : Option (Grid 12) := box27688_13_gram61_run32Rows.map Grid.ofRows
private theorem box27688_13_gram61_run32_eq : (box27688_13_gram61_run0.bind (run row27688Orientation.signs 14 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352)) = box27688_13_gram61_run32 := by decide +kernel

private theorem box27688_13_gram61_run : box27688_13_gram59_right.bind (run row27688Orientation.signs 46 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352b571a940974096b7b39752b6b3a5a67575a3b193b27352736372b571a4715371403132a032709740b3a5b1a575a3b193a173a073914390436371537143717031) = box27688_13_gram61_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352b571a940974096b7b39752b6b3a5a67575a3b193b27352736372b571a4715371403132a032709740b3a5b1a575a3b193a173a073914390436371537143717031 box27688_13_gram61_run0_eq (box27688_13_gram61_run32_eq)

def box27688_13_gram61 : Tree 12 := .close 46 0x52b6b576b573b273b562763263b9b39752b6b26596a3b27352736352b571a940974096b7b39752b6b3a5a67575a3b193b27352736372b571a4715371403132a032709740b3a5b1a575a3b193a173a073914390436371537143717031
private theorem box27688_13_gram61_checked : box27688_13_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram61_run (by decide +kernel)

def box27688_13_gram59 : Tree 12 := .split 7 0x4031b3a9a387b3a5a973b5734371 1 7 (-87857717546406) box27688_13_gram60 box27688_13_gram61
private theorem box27688_13_gram59_checked : box27688_13_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram59_run box27688_13_gram59_left_eq box27688_13_gram59_right_eq box27688_13_gram60_checked box27688_13_gram61_checked

private def box27688_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram58_right.bind (run row27688Orientation.signs 32 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3b2735273a6536352537170515031327052b6b3a5a675b5a375a3b2735273537170515031b375b5a375a3a973b57363723270b3a7a38750736371537132717031))).map Grid.toRows)
private def box27688_13_gram62_run0 : Option (Grid 12) := box27688_13_gram62_run0Rows.map Grid.ofRows
private theorem box27688_13_gram62_run0_eq : (box27688_13_gram58_right.bind (run row27688Orientation.signs 32 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3b2735273a6536352537170515031327052b6b3a5a675b5a375a3b2735273537170515031b375b5a375a3a973b57363723270b3a7a38750736371537132717031)) = box27688_13_gram62_run0 := by decide +kernel

private def box27688_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram62_run0.bind (run row27688Orientation.signs 16 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3))).map Grid.toRows)
private def box27688_13_gram62_run32 : Option (Grid 12) := box27688_13_gram62_run32Rows.map Grid.ofRows
private theorem box27688_13_gram62_run32_eq : (box27688_13_gram62_run0.bind (run row27688Orientation.signs 16 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3)) = box27688_13_gram62_run32 := by decide +kernel

private theorem box27688_13_gram62_run : box27688_13_gram58_right.bind (run row27688Orientation.signs 48 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3b2735273a6536352537170515031327052b6b3a5a675b5a375a3b2735273537170515031b375b5a375a3a973b57363723270b3a7a38750736371537132717031) = box27688_13_gram62_run32 :=
  run_from_eq row27688Orientation.signs 32 16 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3b2735273a6536352537170515031327052b6b3a5a675b5a375a3b2735273537170515031b375b5a375a3a973b57363723270b3a7a38750736371537132717031 box27688_13_gram62_run0_eq (box27688_13_gram62_run32_eq)

def box27688_13_gram62 : Tree 12 := .close 48 0xb76575a3b573b5627652763275325371327063b9b3a752b6b265b7a396a375a3b2735273a6536352537170515031327052b6b3a5a675b5a375a3b2735273537170515031b375b5a375a3a973b57363723270b3a7a38750736371537132717031
private theorem box27688_13_gram62_checked : box27688_13_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram62_run (by decide +kernel)

def box27688_13_gram58 : Tree 12 := .split 0 0x0 3 7 (55966771851372) box27688_13_gram59 box27688_13_gram62
private theorem box27688_13_gram58_checked : box27688_13_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram58_run box27688_13_gram58_left_eq box27688_13_gram58_right_eq box27688_13_gram59_checked box27688_13_gram62_checked

private def box27688_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram57_right.bind (run row27688Orientation.signs 1 0x6371))).map Grid.toRows)
private def box27688_13_gram63_run0 : Option (Grid 12) := box27688_13_gram63_run0Rows.map Grid.ofRows
private theorem box27688_13_gram63_run0_eq : (box27688_13_gram57_right.bind (run row27688Orientation.signs 1 0x6371)) = box27688_13_gram63_run0 := by decide +kernel

private theorem box27688_13_gram63_run : box27688_13_gram57_right.bind (run row27688Orientation.signs 1 0x6371) = box27688_13_gram63_run0 :=
  box27688_13_gram63_run0_eq

private def box27688_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram63_run0 0 0 3 7 (55966771851372) false).map Grid.toRows)
private def box27688_13_gram63_left : Option (Grid 12) := box27688_13_gram63_leftRows.map Grid.ofRows
private theorem box27688_13_gram63_left_eq : splitChild? row27688Orientation.signs box27688_13_gram63_run0 0 0 3 7 (55966771851372) false = box27688_13_gram63_left := by decide +kernel

private def box27688_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram63_run0 0 0 3 7 (55966771851372) true).map Grid.toRows)
private def box27688_13_gram63_right : Option (Grid 12) := box27688_13_gram63_rightRows.map Grid.ofRows
private theorem box27688_13_gram63_right_eq : splitChild? row27688Orientation.signs box27688_13_gram63_run0 0 0 3 7 (55966771851372) true = box27688_13_gram63_right := by decide +kernel

private def box27688_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram63_left.bind (run row27688Orientation.signs 32 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b175914386726152403143a752b675a39083b573b2735273a4715371b3a9b37598a397a375a3a973b5738273a1732173a073637286713270a387817380739843537143717031))).map Grid.toRows)
private def box27688_13_gram64_run0 : Option (Grid 12) := box27688_13_gram64_run0Rows.map Grid.ofRows
private theorem box27688_13_gram64_run0_eq : (box27688_13_gram63_left.bind (run row27688Orientation.signs 32 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b175914386726152403143a752b675a39083b573b2735273a4715371b3a9b37598a397a375a3a973b5738273a1732173a073637286713270a387817380739843537143717031)) = box27688_13_gram64_run0 := by decide +kernel

private def box27688_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram64_run0.bind (run row27688Orientation.signs 32 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b17591438672))).map Grid.toRows)
private def box27688_13_gram64_run32 : Option (Grid 12) := box27688_13_gram64_run32Rows.map Grid.ofRows
private theorem box27688_13_gram64_run32_eq : (box27688_13_gram64_run0.bind (run row27688Orientation.signs 32 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b17591438672)) = box27688_13_gram64_run32 := by decide +kernel

private def box27688_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram64_run32.bind (run row27688Orientation.signs 32 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653))).map Grid.toRows)
private def box27688_13_gram64_run64 : Option (Grid 12) := box27688_13_gram64_run64Rows.map Grid.ofRows
private theorem box27688_13_gram64_run64_eq : (box27688_13_gram64_run32.bind (run row27688Orientation.signs 32 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653)) = box27688_13_gram64_run64 := by decide +kernel

private def box27688_13_gram64_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram64_run64.bind (run row27688Orientation.signs 18 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a5))).map Grid.toRows)
private def box27688_13_gram64_run96 : Option (Grid 12) := box27688_13_gram64_run96Rows.map Grid.ofRows
private theorem box27688_13_gram64_run96_eq : (box27688_13_gram64_run64.bind (run row27688Orientation.signs 18 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a5)) = box27688_13_gram64_run96 := by decide +kernel

private theorem box27688_13_gram64_run : box27688_13_gram63_left.bind (run row27688Orientation.signs 114 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b175914386726152403143a752b675a39083b573b2735273a4715371b3a9b37598a397a375a3a973b5738273a1732173a073637286713270a387817380739843537143717031) = box27688_13_gram64_run96 :=
  run_from_eq row27688Orientation.signs 32 82 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b175914386726152403143a752b675a39083b573b2735273a4715371b3a9b37598a397a375a3a973b5738273a1732173a073637286713270a387817380739843537143717031 box27688_13_gram64_run0_eq (run_from_eq row27688Orientation.signs 32 50 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b17591438672 box27688_13_gram64_run32_eq (run_from_eq row27688Orientation.signs 32 18 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653 box27688_13_gram64_run64_eq (box27688_13_gram64_run96_eq)))

private def box27688_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram64_run96 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27688_13_gram64_left : Option (Grid 12) := box27688_13_gram64_leftRows.map Grid.ofRows
private theorem box27688_13_gram64_left_eq : splitChild? row27688Orientation.signs box27688_13_gram64_run96 0 0 1 7 (-76916731102028) false = box27688_13_gram64_left := by decide +kernel

private def box27688_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram64_run96 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27688_13_gram64_right : Option (Grid 12) := box27688_13_gram64_rightRows.map Grid.ofRows
private theorem box27688_13_gram64_right_eq : splitChild? row27688Orientation.signs box27688_13_gram64_run96 0 0 1 7 (-76916731102028) true = box27688_13_gram64_right := by decide +kernel

private def box27688_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram64_left.bind (run row27688Orientation.signs 1 0x7630))).map Grid.toRows)
private def box27688_13_gram65_run0 : Option (Grid 12) := box27688_13_gram65_run0Rows.map Grid.ofRows
private theorem box27688_13_gram65_run0_eq : (box27688_13_gram64_left.bind (run row27688Orientation.signs 1 0x7630)) = box27688_13_gram65_run0 := by decide +kernel

private theorem box27688_13_gram65_run : box27688_13_gram64_left.bind (run row27688Orientation.signs 1 0x7630) = box27688_13_gram65_run0 :=
  box27688_13_gram65_run0_eq

def box27688_13_gram65 : Tree 12 := .close 1 0x7630
private theorem box27688_13_gram65_checked : box27688_13_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram65_run (by decide +kernel)

private def box27688_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram64_right.bind (run row27688Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27688_13_gram66_run0 : Option (Grid 12) := box27688_13_gram66_run0Rows.map Grid.ofRows
private theorem box27688_13_gram66_run0_eq : (box27688_13_gram64_right.bind (run row27688Orientation.signs 1 0x7310)) = box27688_13_gram66_run0 := by decide +kernel

private theorem box27688_13_gram66_run : box27688_13_gram64_right.bind (run row27688Orientation.signs 1 0x7310) = box27688_13_gram66_run0 :=
  box27688_13_gram66_run0_eq

def box27688_13_gram66 : Tree 12 := .close 1 0x7310
private theorem box27688_13_gram66_checked : box27688_13_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram66_run (by decide +kernel)

def box27688_13_gram64 : Tree 12 := .split 114 0x63b770b6b076b7a360838673b0736072763286b176b1b341b49063b7b376b176b07661a56375b193a673b073b0726072763276b1b871b371b26163b7b17661a56375a673763276b163b96375617596a3a673a6536352763263b952b696a3b2735273a653635263b9b3a5b17596a375a35273b173a653635296715371762152b66185b573b27352738621b3a9b3a56185a67575a353718621a94097409140b175914386726152403143a752b675a39083b573b2735273a4715371b3a9b37598a397a375a3a973b5738273a1732173a073637286713270a387817380739843537143717031 1 7 (-76916731102028) box27688_13_gram65 box27688_13_gram66
private theorem box27688_13_gram64_checked : box27688_13_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram64_run box27688_13_gram64_left_eq box27688_13_gram64_right_eq box27688_13_gram65_checked box27688_13_gram66_checked

private def box27688_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram63_right.bind (run row27688Orientation.signs 16 0x71a3a15252b6b5a3b573b273a2735273a17321733270b3a7a387b3a5b5737031))).map Grid.toRows)
private def box27688_13_gram67_run0 : Option (Grid 12) := box27688_13_gram67_run0Rows.map Grid.ofRows
private theorem box27688_13_gram67_run0_eq : (box27688_13_gram63_right.bind (run row27688Orientation.signs 16 0x71a3a15252b6b5a3b573b273a2735273a17321733270b3a7a387b3a5b5737031)) = box27688_13_gram67_run0 := by decide +kernel

private theorem box27688_13_gram67_run : box27688_13_gram63_right.bind (run row27688Orientation.signs 16 0x71a3a15252b6b5a3b573b273a2735273a17321733270b3a7a387b3a5b5737031) = box27688_13_gram67_run0 :=
  box27688_13_gram67_run0_eq

def box27688_13_gram67 : Tree 12 := .close 16 0x71a3a15252b6b5a3b573b273a2735273a17321733270b3a7a387b3a5b5737031
private theorem box27688_13_gram67_checked : box27688_13_gram67.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram67_run (by decide +kernel)

def box27688_13_gram63 : Tree 12 := .split 1 0x6371 3 7 (55966771851372) box27688_13_gram64 box27688_13_gram67
private theorem box27688_13_gram63_checked : box27688_13_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram63_run box27688_13_gram63_left_eq box27688_13_gram63_right_eq box27688_13_gram64_checked box27688_13_gram67_checked

def box27688_13_gram57 : Tree 12 := .split 6 0x4375547175a3a387a0877031 1 7 (-82387224324217) box27688_13_gram58 box27688_13_gram63
theorem box27688_13_gram57_checked : box27688_13_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram57_run box27688_13_gram57_left_eq box27688_13_gram57_right_eq box27688_13_gram58_checked box27688_13_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
