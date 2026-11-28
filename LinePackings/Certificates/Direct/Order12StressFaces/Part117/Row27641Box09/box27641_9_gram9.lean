module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09.Bounds

/-! # Gram checks for row 27641 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram8_left.bind (run row27641Orientation.signs 1 0xa194))).map Grid.toRows)
private def box27641_9_gram9_run0 : Option (Grid 12) := box27641_9_gram9_run0Rows.map Grid.ofRows
private theorem box27641_9_gram9_run0_eq : (box27641_9_gram8_left.bind (run row27641Orientation.signs 1 0xa194)) = box27641_9_gram9_run0 := by decide +kernel

private theorem box27641_9_gram9_run : box27641_9_gram8_left.bind (run row27641Orientation.signs 1 0xa194) = box27641_9_gram9_run0 :=
  box27641_9_gram9_run0_eq

private def box27641_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram9_run0 0 0 5 9 (-63878512931875) false).map Grid.toRows)
private def box27641_9_gram9_left : Option (Grid 12) := box27641_9_gram9_leftRows.map Grid.ofRows
private theorem box27641_9_gram9_left_eq : splitChild? row27641Orientation.signs box27641_9_gram9_run0 0 0 5 9 (-63878512931875) false = box27641_9_gram9_left := by decide +kernel

private def box27641_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram9_run0 0 0 5 9 (-63878512931875) true).map Grid.toRows)
private def box27641_9_gram9_right : Option (Grid 12) := box27641_9_gram9_rightRows.map Grid.ofRows
private theorem box27641_9_gram9_right_eq : splitChild? row27641Orientation.signs box27641_9_gram9_run0 0 0 5 9 (-63878512931875) true = box27641_9_gram9_right := by decide +kernel

private theorem box27641_9_gram10_run : box27641_9_gram9_left.bind (run row27641Orientation.signs 0 0x0) = box27641_9_gram9_left :=
  run_from_zero row27641Orientation.signs 0 box27641_9_gram9_left

private def box27641_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram9_left 0 0 1 9 (90999953987706) false).map Grid.toRows)
private def box27641_9_gram10_left : Option (Grid 12) := box27641_9_gram10_leftRows.map Grid.ofRows
private theorem box27641_9_gram10_left_eq : splitChild? row27641Orientation.signs box27641_9_gram9_left 0 0 1 9 (90999953987706) false = box27641_9_gram10_left := by decide +kernel

private def box27641_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram9_left 0 0 1 9 (90999953987706) true).map Grid.toRows)
private def box27641_9_gram10_right : Option (Grid 12) := box27641_9_gram10_rightRows.map Grid.ofRows
private theorem box27641_9_gram10_right_eq : splitChild? row27641Orientation.signs box27641_9_gram9_left 0 0 1 9 (90999953987706) true = box27641_9_gram10_right := by decide +kernel

private def box27641_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram10_left.bind (run row27641Orientation.signs 10 0x403186b9b8a997a84391a051a84165b9a1949641))).map Grid.toRows)
private def box27641_9_gram11_run0 : Option (Grid 12) := box27641_9_gram11_run0Rows.map Grid.ofRows
private theorem box27641_9_gram11_run0_eq : (box27641_9_gram10_left.bind (run row27641Orientation.signs 10 0x403186b9b8a997a84391a051a84165b9a1949641)) = box27641_9_gram11_run0 := by decide +kernel

private theorem box27641_9_gram11_run : box27641_9_gram10_left.bind (run row27641Orientation.signs 10 0x403186b9b8a997a84391a051a84165b9a1949641) = box27641_9_gram11_run0 :=
  box27641_9_gram11_run0_eq

private def box27641_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram11_run0 0 0 5 9 (-84159065966855) false).map Grid.toRows)
private def box27641_9_gram11_left : Option (Grid 12) := box27641_9_gram11_leftRows.map Grid.ofRows
private theorem box27641_9_gram11_left_eq : splitChild? row27641Orientation.signs box27641_9_gram11_run0 0 0 5 9 (-84159065966855) false = box27641_9_gram11_left := by decide +kernel

private def box27641_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram11_run0 0 0 5 9 (-84159065966855) true).map Grid.toRows)
private def box27641_9_gram11_right : Option (Grid 12) := box27641_9_gram11_rightRows.map Grid.ofRows
private theorem box27641_9_gram11_right_eq : splitChild? row27641Orientation.signs box27641_9_gram11_run0 0 0 5 9 (-84159065966855) true = box27641_9_gram11_right := by decide +kernel

private def box27641_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram11_left.bind (run row27641Orientation.signs 1 0x75a9))).map Grid.toRows)
private def box27641_9_gram12_run0 : Option (Grid 12) := box27641_9_gram12_run0Rows.map Grid.ofRows
private theorem box27641_9_gram12_run0_eq : (box27641_9_gram11_left.bind (run row27641Orientation.signs 1 0x75a9)) = box27641_9_gram12_run0 := by decide +kernel

private theorem box27641_9_gram12_run : box27641_9_gram11_left.bind (run row27641Orientation.signs 1 0x75a9) = box27641_9_gram12_run0 :=
  box27641_9_gram12_run0_eq

private def box27641_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram12_run0 0 0 1 9 (72340381252772) false).map Grid.toRows)
private def box27641_9_gram12_left : Option (Grid 12) := box27641_9_gram12_leftRows.map Grid.ofRows
private theorem box27641_9_gram12_left_eq : splitChild? row27641Orientation.signs box27641_9_gram12_run0 0 0 1 9 (72340381252772) false = box27641_9_gram12_left := by decide +kernel

private def box27641_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram12_run0 0 0 1 9 (72340381252772) true).map Grid.toRows)
private def box27641_9_gram12_right : Option (Grid 12) := box27641_9_gram12_rightRows.map Grid.ofRows
private theorem box27641_9_gram12_right_eq : splitChild? row27641Orientation.signs box27641_9_gram12_run0 0 0 1 9 (72340381252772) true = box27641_9_gram12_right := by decide +kernel

private def box27641_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram12_left.bind (run row27641Orientation.signs 28 0xa950a94050a9a08770957062809150917681a84186417190612071a5a1958694a1948194719460949184849386914391a091409196419041))).map Grid.toRows)
private def box27641_9_gram13_run0 : Option (Grid 12) := box27641_9_gram13_run0Rows.map Grid.ofRows
private theorem box27641_9_gram13_run0_eq : (box27641_9_gram12_left.bind (run row27641Orientation.signs 28 0xa950a94050a9a08770957062809150917681a84186417190612071a5a1958694a1948194719460949184849386914391a091409196419041)) = box27641_9_gram13_run0 := by decide +kernel

private theorem box27641_9_gram13_run : box27641_9_gram12_left.bind (run row27641Orientation.signs 28 0xa950a94050a9a08770957062809150917681a84186417190612071a5a1958694a1948194719460949184849386914391a091409196419041) = box27641_9_gram13_run0 :=
  box27641_9_gram13_run0_eq

def box27641_9_gram13 : Tree 12 := .close 28 0xa950a94050a9a08770957062809150917681a84186417190612071a5a1958694a1948194719460949184849386914391a091409196419041
private theorem box27641_9_gram13_checked : box27641_9_gram13.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram13_run (by decide +kernel)

private def box27641_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram12_right.bind (run row27641Orientation.signs 12 0x71837398a89797a88491a0918091a8416394609481939031))).map Grid.toRows)
private def box27641_9_gram14_run0 : Option (Grid 12) := box27641_9_gram14_run0Rows.map Grid.ofRows
private theorem box27641_9_gram14_run0_eq : (box27641_9_gram12_right.bind (run row27641Orientation.signs 12 0x71837398a89797a88491a0918091a8416394609481939031)) = box27641_9_gram14_run0 := by decide +kernel

private theorem box27641_9_gram14_run : box27641_9_gram12_right.bind (run row27641Orientation.signs 12 0x71837398a89797a88491a0918091a8416394609481939031) = box27641_9_gram14_run0 :=
  box27641_9_gram14_run0_eq

private def box27641_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram14_run0 0 0 5 9 (-94299342484345) false).map Grid.toRows)
private def box27641_9_gram14_left : Option (Grid 12) := box27641_9_gram14_leftRows.map Grid.ofRows
private theorem box27641_9_gram14_left_eq : splitChild? row27641Orientation.signs box27641_9_gram14_run0 0 0 5 9 (-94299342484345) false = box27641_9_gram14_left := by decide +kernel

private def box27641_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram14_run0 0 0 5 9 (-94299342484345) true).map Grid.toRows)
private def box27641_9_gram14_right : Option (Grid 12) := box27641_9_gram14_rightRows.map Grid.ofRows
private theorem box27641_9_gram14_right_eq : splitChild? row27641Orientation.signs box27641_9_gram14_run0 0 0 5 9 (-94299342484345) true = box27641_9_gram14_right := by decide +kernel

private def box27641_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram14_left.bind (run row27641Orientation.signs 5 0x549071a5509175a950a9))).map Grid.toRows)
private def box27641_9_gram15_run0 : Option (Grid 12) := box27641_9_gram15_run0Rows.map Grid.ofRows
private theorem box27641_9_gram15_run0_eq : (box27641_9_gram14_left.bind (run row27641Orientation.signs 5 0x549071a5509175a950a9)) = box27641_9_gram15_run0 := by decide +kernel

private theorem box27641_9_gram15_run : box27641_9_gram14_left.bind (run row27641Orientation.signs 5 0x549071a5509175a950a9) = box27641_9_gram15_run0 :=
  box27641_9_gram15_run0_eq

private def box27641_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram15_run0 0 0 1 9 (81670167620239) false).map Grid.toRows)
private def box27641_9_gram15_left : Option (Grid 12) := box27641_9_gram15_leftRows.map Grid.ofRows
private theorem box27641_9_gram15_left_eq : splitChild? row27641Orientation.signs box27641_9_gram15_run0 0 0 1 9 (81670167620239) false = box27641_9_gram15_left := by decide +kernel

private def box27641_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram15_run0 0 0 1 9 (81670167620239) true).map Grid.toRows)
private def box27641_9_gram15_right : Option (Grid 12) := box27641_9_gram15_rightRows.map Grid.ofRows
private theorem box27641_9_gram15_right_eq : splitChild? row27641Orientation.signs box27641_9_gram15_run0 0 0 1 9 (81670167620239) true = box27641_9_gram15_right := by decide +kernel

private def box27641_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram15_left.bind (run row27641Orientation.signs 18 0xa087a054706280917681a841612060949654865485938193869184915491539150914091))).map Grid.toRows)
private def box27641_9_gram16_run0 : Option (Grid 12) := box27641_9_gram16_run0Rows.map Grid.ofRows
private theorem box27641_9_gram16_run0_eq : (box27641_9_gram15_left.bind (run row27641Orientation.signs 18 0xa087a054706280917681a841612060949654865485938193869184915491539150914091)) = box27641_9_gram16_run0 := by decide +kernel

private theorem box27641_9_gram16_run : box27641_9_gram15_left.bind (run row27641Orientation.signs 18 0xa087a054706280917681a841612060949654865485938193869184915491539150914091) = box27641_9_gram16_run0 :=
  box27641_9_gram16_run0_eq

def box27641_9_gram16 : Tree 12 := .close 18 0xa087a054706280917681a841612060949654865485938193869184915491539150914091
private theorem box27641_9_gram16_checked : box27641_9_gram16.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram16_run (by decide +kernel)

private def box27641_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram15_right.bind (run row27641Orientation.signs 19 0xa087706280917681a8416120609496548654a154859384938193869184915491539143919031))).map Grid.toRows)
private def box27641_9_gram17_run0 : Option (Grid 12) := box27641_9_gram17_run0Rows.map Grid.ofRows
private theorem box27641_9_gram17_run0_eq : (box27641_9_gram15_right.bind (run row27641Orientation.signs 19 0xa087706280917681a8416120609496548654a154859384938193869184915491539143919031)) = box27641_9_gram17_run0 := by decide +kernel

private theorem box27641_9_gram17_run : box27641_9_gram15_right.bind (run row27641Orientation.signs 19 0xa087706280917681a8416120609496548654a154859384938193869184915491539143919031) = box27641_9_gram17_run0 :=
  box27641_9_gram17_run0_eq

def box27641_9_gram17 : Tree 12 := .close 19 0xa087706280917681a8416120609496548654a154859384938193869184915491539143919031
private theorem box27641_9_gram17_checked : box27641_9_gram17.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram17_run (by decide +kernel)

def box27641_9_gram15 : Tree 12 := .split 5 0x549071a5509175a950a9 1 9 (81670167620239) box27641_9_gram16 box27641_9_gram17
private theorem box27641_9_gram15_checked : box27641_9_gram15.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram15_run box27641_9_gram15_left_eq box27641_9_gram15_right_eq box27641_9_gram16_checked box27641_9_gram17_checked

private def box27641_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram14_right.bind (run row27641Orientation.signs 21 0xa0877095706297817681612071a560949654865486915491a841549096507598a19565b3859353915091))).map Grid.toRows)
private def box27641_9_gram18_run0 : Option (Grid 12) := box27641_9_gram18_run0Rows.map Grid.ofRows
private theorem box27641_9_gram18_run0_eq : (box27641_9_gram14_right.bind (run row27641Orientation.signs 21 0xa0877095706297817681612071a560949654865486915491a841549096507598a19565b3859353915091)) = box27641_9_gram18_run0 := by decide +kernel

private theorem box27641_9_gram18_run : box27641_9_gram14_right.bind (run row27641Orientation.signs 21 0xa0877095706297817681612071a560949654865486915491a841549096507598a19565b3859353915091) = box27641_9_gram18_run0 :=
  box27641_9_gram18_run0_eq

def box27641_9_gram18 : Tree 12 := .close 21 0xa0877095706297817681612071a560949654865486915491a841549096507598a19565b3859353915091
private theorem box27641_9_gram18_checked : box27641_9_gram18.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram18_run (by decide +kernel)

def box27641_9_gram14 : Tree 12 := .split 12 0x71837398a89797a88491a0918091a8416394609481939031 5 9 (-94299342484345) box27641_9_gram15 box27641_9_gram18
private theorem box27641_9_gram14_checked : box27641_9_gram14.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram14_run box27641_9_gram14_left_eq box27641_9_gram14_right_eq box27641_9_gram15_checked box27641_9_gram18_checked

def box27641_9_gram12 : Tree 12 := .split 1 0x75a9 1 9 (72340381252772) box27641_9_gram13 box27641_9_gram14
private theorem box27641_9_gram12_checked : box27641_9_gram12.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram12_run box27641_9_gram12_left_eq box27641_9_gram12_right_eq box27641_9_gram13_checked box27641_9_gram14_checked

private def box27641_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram11_right.bind (run row27641Orientation.signs 32 0x61a465b3a6516350506197a861a46394609465b3a69196506350639465b35061a6516051964161a463946094a6915091964150a961a4a691a091a8417598a1958593))).map Grid.toRows)
private def box27641_9_gram19_run0 : Option (Grid 12) := box27641_9_gram19_run0Rows.map Grid.ofRows
private theorem box27641_9_gram19_run0_eq : (box27641_9_gram11_right.bind (run row27641Orientation.signs 32 0x61a465b3a6516350506197a861a46394609465b3a69196506350639465b35061a6516051964161a463946094a6915091964150a961a4a691a091a8417598a1958593)) = box27641_9_gram19_run0 := by decide +kernel

private def box27641_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram19_run0.bind (run row27641Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27641_9_gram19_run32 : Option (Grid 12) := box27641_9_gram19_run32Rows.map Grid.ofRows
private theorem box27641_9_gram19_run32_eq : (box27641_9_gram19_run0.bind (run row27641Orientation.signs 1 0x61a4)) = box27641_9_gram19_run32 := by decide +kernel

private theorem box27641_9_gram19_run : box27641_9_gram11_right.bind (run row27641Orientation.signs 33 0x61a465b3a6516350506197a861a46394609465b3a69196506350639465b35061a6516051964161a463946094a6915091964150a961a4a691a091a8417598a1958593) = box27641_9_gram19_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x61a465b3a6516350506197a861a46394609465b3a69196506350639465b35061a6516051964161a463946094a6915091964150a961a4a691a091a8417598a1958593 box27641_9_gram19_run0_eq (box27641_9_gram19_run32_eq)

private def box27641_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram19_run32 0 0 1 9 (72340381252772) false).map Grid.toRows)
private def box27641_9_gram19_left : Option (Grid 12) := box27641_9_gram19_leftRows.map Grid.ofRows
private theorem box27641_9_gram19_left_eq : splitChild? row27641Orientation.signs box27641_9_gram19_run32 0 0 1 9 (72340381252772) false = box27641_9_gram19_left := by decide +kernel

private def box27641_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram19_run32 0 0 1 9 (72340381252772) true).map Grid.toRows)
private def box27641_9_gram19_right : Option (Grid 12) := box27641_9_gram19_rightRows.map Grid.ofRows
private theorem box27641_9_gram19_right_eq : splitChild? row27641Orientation.signs box27641_9_gram19_run32 0 0 1 9 (72340381252772) true = box27641_9_gram19_right := by decide +kernel

private def box27641_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram19_left.bind (run row27641Orientation.signs 2 0x65919651))).map Grid.toRows)
private def box27641_9_gram20_run0 : Option (Grid 12) := box27641_9_gram20_run0Rows.map Grid.ofRows
private theorem box27641_9_gram20_run0_eq : (box27641_9_gram19_left.bind (run row27641Orientation.signs 2 0x65919651)) = box27641_9_gram20_run0 := by decide +kernel

private theorem box27641_9_gram20_run : box27641_9_gram19_left.bind (run row27641Orientation.signs 2 0x65919651) = box27641_9_gram20_run0 :=
  box27641_9_gram20_run0_eq

def box27641_9_gram20 : Tree 12 := .close 2 0x65919651
private theorem box27641_9_gram20_checked : box27641_9_gram20.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram20_run (by decide +kernel)

private def box27641_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram19_right.bind (run row27641Orientation.signs 22 0xa087a0957095a964706280917681a651a841612086b9759871a5b89560948593819386915391509196519031))).map Grid.toRows)
private def box27641_9_gram21_run0 : Option (Grid 12) := box27641_9_gram21_run0Rows.map Grid.ofRows
private theorem box27641_9_gram21_run0_eq : (box27641_9_gram19_right.bind (run row27641Orientation.signs 22 0xa087a0957095a964706280917681a651a841612086b9759871a5b89560948593819386915391509196519031)) = box27641_9_gram21_run0 := by decide +kernel

private theorem box27641_9_gram21_run : box27641_9_gram19_right.bind (run row27641Orientation.signs 22 0xa087a0957095a964706280917681a651a841612086b9759871a5b89560948593819386915391509196519031) = box27641_9_gram21_run0 :=
  box27641_9_gram21_run0_eq

def box27641_9_gram21 : Tree 12 := .close 22 0xa087a0957095a964706280917681a651a841612086b9759871a5b89560948593819386915391509196519031
private theorem box27641_9_gram21_checked : box27641_9_gram21.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram21_run (by decide +kernel)

def box27641_9_gram19 : Tree 12 := .split 33 0x61a465b3a6516350506197a861a46394609465b3a69196506350639465b35061a6516051964161a463946094a6915091964150a961a4a691a091a8417598a1958593 1 9 (72340381252772) box27641_9_gram20 box27641_9_gram21
private theorem box27641_9_gram19_checked : box27641_9_gram19.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram19_run box27641_9_gram19_left_eq box27641_9_gram19_right_eq box27641_9_gram20_checked box27641_9_gram21_checked

def box27641_9_gram11 : Tree 12 := .split 10 0x403186b9b8a997a84391a051a84165b9a1949641 5 9 (-84159065966855) box27641_9_gram12 box27641_9_gram19
private theorem box27641_9_gram11_checked : box27641_9_gram11.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram11_run box27641_9_gram11_left_eq box27641_9_gram11_right_eq box27641_9_gram12_checked box27641_9_gram19_checked

private def box27641_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091))).map Grid.toRows)
private def box27641_9_gram22_run0 : Option (Grid 12) := box27641_9_gram22_run0Rows.map Grid.ofRows
private theorem box27641_9_gram22_run0_eq : (box27641_9_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091)) = box27641_9_gram22_run0 := by decide +kernel

private theorem box27641_9_gram22_run : box27641_9_gram10_right.bind (run row27641Orientation.signs 9 0x7183739897a8a051a841a195819396b15091) = box27641_9_gram22_run0 :=
  box27641_9_gram22_run0_eq

private def box27641_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram22_run0 0 0 5 9 (-84159065966855) false).map Grid.toRows)
private def box27641_9_gram22_left : Option (Grid 12) := box27641_9_gram22_leftRows.map Grid.ofRows
private theorem box27641_9_gram22_left_eq : splitChild? row27641Orientation.signs box27641_9_gram22_run0 0 0 5 9 (-84159065966855) false = box27641_9_gram22_left := by decide +kernel

private def box27641_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram22_run0 0 0 5 9 (-84159065966855) true).map Grid.toRows)
private def box27641_9_gram22_right : Option (Grid 12) := box27641_9_gram22_rightRows.map Grid.ofRows
private theorem box27641_9_gram22_right_eq : splitChild? row27641Orientation.signs box27641_9_gram22_run0 0 0 5 9 (-84159065966855) true = box27641_9_gram22_right := by decide +kernel

private def box27641_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram22_left.bind (run row27641Orientation.signs 4 0xa89771a575a9a195))).map Grid.toRows)
private def box27641_9_gram23_run0 : Option (Grid 12) := box27641_9_gram23_run0Rows.map Grid.ofRows
private theorem box27641_9_gram23_run0_eq : (box27641_9_gram22_left.bind (run row27641Orientation.signs 4 0xa89771a575a9a195)) = box27641_9_gram23_run0 := by decide +kernel

private theorem box27641_9_gram23_run : box27641_9_gram22_left.bind (run row27641Orientation.signs 4 0xa89771a575a9a195) = box27641_9_gram23_run0 :=
  box27641_9_gram23_run0_eq

private def box27641_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram23_run0 0 0 1 9 (110237846303420) false).map Grid.toRows)
private def box27641_9_gram23_left : Option (Grid 12) := box27641_9_gram23_leftRows.map Grid.ofRows
private theorem box27641_9_gram23_left_eq : splitChild? row27641Orientation.signs box27641_9_gram23_run0 0 0 1 9 (110237846303420) false = box27641_9_gram23_left := by decide +kernel

private def box27641_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram23_run0 0 0 1 9 (110237846303420) true).map Grid.toRows)
private def box27641_9_gram23_right : Option (Grid 12) := box27641_9_gram23_rightRows.map Grid.ofRows
private theorem box27641_9_gram23_right_eq : splitChild? row27641Orientation.signs box27641_9_gram23_run0 0 0 1 9 (110237846303420) true = box27641_9_gram23_right := by decide +kernel

private def box27641_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram23_left.bind (run row27641Orientation.signs 23 0x71933210b8a997a87398a897a987a841216097a8609484918091a8418641a3414031639481934391a09150919031))).map Grid.toRows)
private def box27641_9_gram24_run0 : Option (Grid 12) := box27641_9_gram24_run0Rows.map Grid.ofRows
private theorem box27641_9_gram24_run0_eq : (box27641_9_gram23_left.bind (run row27641Orientation.signs 23 0x71933210b8a997a87398a897a987a841216097a8609484918091a8418641a3414031639481934391a09150919031)) = box27641_9_gram24_run0 := by decide +kernel

private theorem box27641_9_gram24_run : box27641_9_gram23_left.bind (run row27641Orientation.signs 23 0x71933210b8a997a87398a897a987a841216097a8609484918091a8418641a3414031639481934391a09150919031) = box27641_9_gram24_run0 :=
  box27641_9_gram24_run0_eq

private def box27641_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram24_run0 0 0 5 9 (-94299342484345) false).map Grid.toRows)
private def box27641_9_gram24_left : Option (Grid 12) := box27641_9_gram24_leftRows.map Grid.ofRows
private theorem box27641_9_gram24_left_eq : splitChild? row27641Orientation.signs box27641_9_gram24_run0 0 0 5 9 (-94299342484345) false = box27641_9_gram24_left := by decide +kernel

private def box27641_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram24_run0 0 0 5 9 (-94299342484345) true).map Grid.toRows)
private def box27641_9_gram24_right : Option (Grid 12) := box27641_9_gram24_rightRows.map Grid.ofRows
private theorem box27641_9_gram24_right_eq : splitChild? row27641Orientation.signs box27641_9_gram24_run0 0 0 5 9 (-94299342484345) true = box27641_9_gram24_right := by decide +kernel

private def box27641_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram24_left.bind (run row27641Orientation.signs 32 0xa087a064a6b36372607270627681b3a973a971a970a997a87398a897a987ba95719386919781a841a341a94071ba86b9b7a9ba95b895a395b195a195a09585935091))).map Grid.toRows)
private def box27641_9_gram25_run0 : Option (Grid 12) := box27641_9_gram25_run0Rows.map Grid.ofRows
private theorem box27641_9_gram25_run0_eq : (box27641_9_gram24_left.bind (run row27641Orientation.signs 32 0xa087a064a6b36372607270627681b3a973a971a970a997a87398a897a987ba95719386919781a841a341a94071ba86b9b7a9ba95b895a395b195a195a09585935091)) = box27641_9_gram25_run0 := by decide +kernel

private def box27641_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram25_run0.bind (run row27641Orientation.signs 1 0xa087))).map Grid.toRows)
private def box27641_9_gram25_run32 : Option (Grid 12) := box27641_9_gram25_run32Rows.map Grid.ofRows
private theorem box27641_9_gram25_run32_eq : (box27641_9_gram25_run0.bind (run row27641Orientation.signs 1 0xa087)) = box27641_9_gram25_run32 := by decide +kernel

private theorem box27641_9_gram25_run : box27641_9_gram24_left.bind (run row27641Orientation.signs 33 0xa087a064a6b36372607270627681b3a973a971a970a997a87398a897a987ba95719386919781a841a341a94071ba86b9b7a9ba95b895a395b195a195a09585935091) = box27641_9_gram25_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0xa087a064a6b36372607270627681b3a973a971a970a997a87398a897a987ba95719386919781a841a341a94071ba86b9b7a9ba95b895a395b195a195a09585935091 box27641_9_gram25_run0_eq (box27641_9_gram25_run32_eq)

def box27641_9_gram25 : Tree 12 := .close 33 0xa087a064a6b36372607270627681b3a973a971a970a997a87398a897a987ba95719386919781a841a341a94071ba86b9b7a9ba95b895a395b195a195a09585935091
private theorem box27641_9_gram25_checked : box27641_9_gram25.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram25_run (by decide +kernel)

private def box27641_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram24_right.bind (run row27641Orientation.signs 32 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a9739871a57193978173bab7a975a9739871a5ba957193978175a997a8a98771a57193a841a34173bab7a975a9ba95b195a195a095))).map Grid.toRows)
private def box27641_9_gram26_run0 : Option (Grid 12) := box27641_9_gram26_run0Rows.map Grid.ofRows
private theorem box27641_9_gram26_run0_eq : (box27641_9_gram24_right.bind (run row27641Orientation.signs 32 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a9739871a57193978173bab7a975a9739871a5ba957193978175a997a8a98771a57193a841a34173bab7a975a9ba95b195a195a095)) = box27641_9_gram26_run0 := by decide +kernel

private def box27641_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram26_run0.bind (run row27641Orientation.signs 32 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a8))).map Grid.toRows)
private def box27641_9_gram26_run32 : Option (Grid 12) := box27641_9_gram26_run32Rows.map Grid.ofRows
private theorem box27641_9_gram26_run32_eq : (box27641_9_gram26_run0.bind (run row27641Orientation.signs 32 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a8)) = box27641_9_gram26_run32 := by decide +kernel

private def box27641_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram26_run32.bind (run row27641Orientation.signs 16 0x73a971a970a97398a187a0877193607270627691978171a970a9739871939781))).map Grid.toRows)
private def box27641_9_gram26_run64 : Option (Grid 12) := box27641_9_gram26_run64Rows.map Grid.ofRows
private theorem box27641_9_gram26_run64_eq : (box27641_9_gram26_run32.bind (run row27641Orientation.signs 16 0x73a971a970a97398a187a0877193607270627691978171a970a9739871939781)) = box27641_9_gram26_run64 := by decide +kernel

private theorem box27641_9_gram26_run : box27641_9_gram24_right.bind (run row27641Orientation.signs 80 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a9739871a57193978173bab7a975a9739871a5ba957193978175a997a8a98771a57193a841a34173bab7a975a9ba95b195a195a095) = box27641_9_gram26_run64 :=
  run_from_eq row27641Orientation.signs 32 48 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a9739871a57193978173bab7a975a9739871a5ba957193978175a997a8a98771a57193a841a34173bab7a975a9ba95b195a195a095 box27641_9_gram26_run0_eq (run_from_eq row27641Orientation.signs 32 16 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a8 box27641_9_gram26_run32_eq (box27641_9_gram26_run64_eq))

private def box27641_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram26_run64 0 0 1 9 (100618900145563) false).map Grid.toRows)
private def box27641_9_gram26_left : Option (Grid 12) := box27641_9_gram26_leftRows.map Grid.ofRows
private theorem box27641_9_gram26_left_eq : splitChild? row27641Orientation.signs box27641_9_gram26_run64 0 0 1 9 (100618900145563) false = box27641_9_gram26_left := by decide +kernel

private def box27641_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram26_run64 0 0 1 9 (100618900145563) true).map Grid.toRows)
private def box27641_9_gram26_right : Option (Grid 12) := box27641_9_gram26_rightRows.map Grid.ofRows
private theorem box27641_9_gram26_right_eq : splitChild? row27641Orientation.signs box27641_9_gram26_run64 0 0 1 9 (100618900145563) true = box27641_9_gram26_right := by decide +kernel

private def box27641_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram26_left.bind (run row27641Orientation.signs 8 0x70627691609197819671903171907620))).map Grid.toRows)
private def box27641_9_gram27_run0 : Option (Grid 12) := box27641_9_gram27_run0Rows.map Grid.ofRows
private theorem box27641_9_gram27_run0_eq : (box27641_9_gram26_left.bind (run row27641Orientation.signs 8 0x70627691609197819671903171907620)) = box27641_9_gram27_run0 := by decide +kernel

private theorem box27641_9_gram27_run : box27641_9_gram26_left.bind (run row27641Orientation.signs 8 0x70627691609197819671903171907620) = box27641_9_gram27_run0 :=
  box27641_9_gram27_run0_eq

def box27641_9_gram27 : Tree 12 := .close 8 0x70627691609197819671903171907620
private theorem box27641_9_gram27_checked : box27641_9_gram27.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram27_run (by decide +kernel)

private def box27641_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram26_right.bind (run row27641Orientation.signs 10 0x8064607286917691978186718690967071307620))).map Grid.toRows)
private def box27641_9_gram28_run0 : Option (Grid 12) := box27641_9_gram28_run0Rows.map Grid.ofRows
private theorem box27641_9_gram28_run0_eq : (box27641_9_gram26_right.bind (run row27641Orientation.signs 10 0x8064607286917691978186718690967071307620)) = box27641_9_gram28_run0 := by decide +kernel

private theorem box27641_9_gram28_run : box27641_9_gram26_right.bind (run row27641Orientation.signs 10 0x8064607286917691978186718690967071307620) = box27641_9_gram28_run0 :=
  box27641_9_gram28_run0_eq

def box27641_9_gram28 : Tree 12 := .close 10 0x8064607286917691978186718690967071307620
private theorem box27641_9_gram28_checked : box27641_9_gram28.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram28_run (by decide +kernel)

def box27641_9_gram26 : Tree 12 := .split 80 0x73a971a970a97398a187a0877193607270627691978171a970a973987193978171bab7a9739871a57193978175a9739871a57193978175a9739871a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a997a87398a89771a57193978175a9739871a57193978173bab7a975a9739871a5ba957193978175a997a8a98771a57193a841a34173bab7a975a9ba95b195a195a095 1 9 (100618900145563) box27641_9_gram27 box27641_9_gram28
private theorem box27641_9_gram26_checked : box27641_9_gram26.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram26_run box27641_9_gram26_left_eq box27641_9_gram26_right_eq box27641_9_gram27_checked box27641_9_gram28_checked

def box27641_9_gram24 : Tree 12 := .split 23 0x71933210b8a997a87398a897a987a841216097a8609484918091a8418641a3414031639481934391a09150919031 5 9 (-94299342484345) box27641_9_gram25 box27641_9_gram26
private theorem box27641_9_gram24_checked : box27641_9_gram24.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram24_run box27641_9_gram24_left_eq box27641_9_gram24_right_eq box27641_9_gram25_checked box27641_9_gram26_checked

private def box27641_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram23_right.bind (run row27641Orientation.signs 20 0x7062768186b9b8a971a970a997a8a987ba9560947193a8414031a1848493819396b14391a0919031))).map Grid.toRows)
private def box27641_9_gram29_run0 : Option (Grid 12) := box27641_9_gram29_run0Rows.map Grid.ofRows
private theorem box27641_9_gram29_run0_eq : (box27641_9_gram23_right.bind (run row27641Orientation.signs 20 0x7062768186b9b8a971a970a997a8a987ba9560947193a8414031a1848493819396b14391a0919031)) = box27641_9_gram29_run0 := by decide +kernel

private theorem box27641_9_gram29_run : box27641_9_gram23_right.bind (run row27641Orientation.signs 20 0x7062768186b9b8a971a970a997a8a987ba9560947193a8414031a1848493819396b14391a0919031) = box27641_9_gram29_run0 :=
  box27641_9_gram29_run0_eq

def box27641_9_gram29 : Tree 12 := .close 20 0x7062768186b9b8a971a970a997a8a987ba9560947193a8414031a1848493819396b14391a0919031
private theorem box27641_9_gram29_checked : box27641_9_gram29.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram29_run (by decide +kernel)

def box27641_9_gram23 : Tree 12 := .split 4 0xa89771a575a9a195 1 9 (110237846303420) box27641_9_gram24 box27641_9_gram29
private theorem box27641_9_gram23_checked : box27641_9_gram23.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram23_run box27641_9_gram23_left_eq box27641_9_gram23_right_eq box27641_9_gram24_checked box27641_9_gram29_checked

private def box27641_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram22_right.bind (run row27641Orientation.signs 3 0xa89775988593))).map Grid.toRows)
private def box27641_9_gram30_run0 : Option (Grid 12) := box27641_9_gram30_run0Rows.map Grid.ofRows
private theorem box27641_9_gram30_run0_eq : (box27641_9_gram22_right.bind (run row27641Orientation.signs 3 0xa89775988593)) = box27641_9_gram30_run0 := by decide +kernel

private theorem box27641_9_gram30_run : box27641_9_gram22_right.bind (run row27641Orientation.signs 3 0xa89775988593) = box27641_9_gram30_run0 :=
  box27641_9_gram30_run0_eq

private def box27641_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram30_run0 0 0 1 9 (110237846303420) false).map Grid.toRows)
private def box27641_9_gram30_left : Option (Grid 12) := box27641_9_gram30_leftRows.map Grid.ofRows
private theorem box27641_9_gram30_left_eq : splitChild? row27641Orientation.signs box27641_9_gram30_run0 0 0 1 9 (110237846303420) false = box27641_9_gram30_left := by decide +kernel

private def box27641_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram30_run0 0 0 1 9 (110237846303420) true).map Grid.toRows)
private def box27641_9_gram30_right : Option (Grid 12) := box27641_9_gram30_rightRows.map Grid.ofRows
private theorem box27641_9_gram30_right_eq : splitChild? row27641Orientation.signs box27641_9_gram30_run0 0 0 1 9 (110237846303420) true = box27641_9_gram30_right := by decide +kernel

private def box27641_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram30_left.bind (run row27641Orientation.signs 31 0xa087706276818641612070a9a095609471938691978171a5965471935491549086b997a87598b895859180915091a84150314031819353914391a0919031))).map Grid.toRows)
private def box27641_9_gram31_run0 : Option (Grid 12) := box27641_9_gram31_run0Rows.map Grid.ofRows
private theorem box27641_9_gram31_run0_eq : (box27641_9_gram30_left.bind (run row27641Orientation.signs 31 0xa087706276818641612070a9a095609471938691978171a5965471935491549086b997a87598b895859180915091a84150314031819353914391a0919031)) = box27641_9_gram31_run0 := by decide +kernel

private theorem box27641_9_gram31_run : box27641_9_gram30_left.bind (run row27641Orientation.signs 31 0xa087706276818641612070a9a095609471938691978171a5965471935491549086b997a87598b895859180915091a84150314031819353914391a0919031) = box27641_9_gram31_run0 :=
  box27641_9_gram31_run0_eq

def box27641_9_gram31 : Tree 12 := .close 31 0xa087706276818641612070a9a095609471938691978171a5965471935491549086b997a87598b895859180915091a84150314031819353914391a0919031
private theorem box27641_9_gram31_checked : box27641_9_gram31.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram31_run (by decide +kernel)

private def box27641_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram30_right.bind (run row27641Orientation.signs 32 0x7062768170a971a8a897a09771a5a184a1937193978386918641612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031))).map Grid.toRows)
private def box27641_9_gram32_run0 : Option (Grid 12) := box27641_9_gram32_run0Rows.map Grid.ofRows
private theorem box27641_9_gram32_run0_eq : (box27641_9_gram30_right.bind (run row27641Orientation.signs 32 0x7062768170a971a8a897a09771a5a184a1937193978386918641612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031)) = box27641_9_gram32_run0 := by decide +kernel

private def box27641_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram32_run0.bind (run row27641Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27641_9_gram32_run32 : Option (Grid 12) := box27641_9_gram32_run32Rows.map Grid.ofRows
private theorem box27641_9_gram32_run32_eq : (box27641_9_gram32_run0.bind (run row27641Orientation.signs 1 0x7062)) = box27641_9_gram32_run32 := by decide +kernel

private theorem box27641_9_gram32_run : box27641_9_gram30_right.bind (run row27641Orientation.signs 33 0x7062768170a971a8a897a09771a5a184a1937193978386918641612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031) = box27641_9_gram32_run32 :=
  run_from_eq row27641Orientation.signs 32 1 0x7062768170a971a8a897a09771a5a184a1937193978386918641612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031 box27641_9_gram32_run0_eq (box27641_9_gram32_run32_eq)

def box27641_9_gram32 : Tree 12 := .close 33 0x7062768170a971a8a897a09771a5a184a1937193978386918641612086b9b8a975a973a970a997a8a398a9876094a841a3414031a1958493819396b14391a0919031
private theorem box27641_9_gram32_checked : box27641_9_gram32.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram32_run (by decide +kernel)

def box27641_9_gram30 : Tree 12 := .split 3 0xa89775988593 1 9 (110237846303420) box27641_9_gram31 box27641_9_gram32
private theorem box27641_9_gram30_checked : box27641_9_gram30.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram30_run box27641_9_gram30_left_eq box27641_9_gram30_right_eq box27641_9_gram31_checked box27641_9_gram32_checked

def box27641_9_gram22 : Tree 12 := .split 9 0x7183739897a8a051a841a195819396b15091 5 9 (-84159065966855) box27641_9_gram23 box27641_9_gram30
private theorem box27641_9_gram22_checked : box27641_9_gram22.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram22_run box27641_9_gram22_left_eq box27641_9_gram22_right_eq box27641_9_gram23_checked box27641_9_gram30_checked

def box27641_9_gram10 : Tree 12 := .split 0 0x0 1 9 (90999953987706) box27641_9_gram11 box27641_9_gram22
private theorem box27641_9_gram10_checked : box27641_9_gram10.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram10_run box27641_9_gram10_left_eq box27641_9_gram10_right_eq box27641_9_gram11_checked box27641_9_gram22_checked

private def box27641_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram9_right.bind (run row27641Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27641_9_gram33_run0 : Option (Grid 12) := box27641_9_gram33_run0Rows.map Grid.ofRows
private theorem box27641_9_gram33_run0_eq : (box27641_9_gram9_right.bind (run row27641Orientation.signs 1 0x8593)) = box27641_9_gram33_run0 := by decide +kernel

private theorem box27641_9_gram33_run : box27641_9_gram9_right.bind (run row27641Orientation.signs 1 0x8593) = box27641_9_gram33_run0 :=
  box27641_9_gram33_run0_eq

private def box27641_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram33_run0 0 0 1 9 (90999953987706) false).map Grid.toRows)
private def box27641_9_gram33_left : Option (Grid 12) := box27641_9_gram33_leftRows.map Grid.ofRows
private theorem box27641_9_gram33_left_eq : splitChild? row27641Orientation.signs box27641_9_gram33_run0 0 0 1 9 (90999953987706) false = box27641_9_gram33_left := by decide +kernel

private def box27641_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram33_run0 0 0 1 9 (90999953987706) true).map Grid.toRows)
private def box27641_9_gram33_right : Option (Grid 12) := box27641_9_gram33_rightRows.map Grid.ofRows
private theorem box27641_9_gram33_right_eq : splitChild? row27641Orientation.signs box27641_9_gram33_run0 0 0 1 9 (90999953987706) true = box27641_9_gram33_right := by decide +kernel

private def box27641_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram33_left.bind (run row27641Orientation.signs 14 0x619565a491a461a4a194a96496a154a1a691a6519641a195a1946591))).map Grid.toRows)
private def box27641_9_gram34_run0 : Option (Grid 12) := box27641_9_gram34_run0Rows.map Grid.ofRows
private theorem box27641_9_gram34_run0_eq : (box27641_9_gram33_left.bind (run row27641Orientation.signs 14 0x619565a491a461a4a194a96496a154a1a691a6519641a195a1946591)) = box27641_9_gram34_run0 := by decide +kernel

private theorem box27641_9_gram34_run : box27641_9_gram33_left.bind (run row27641Orientation.signs 14 0x619565a491a461a4a194a96496a154a1a691a6519641a195a1946591) = box27641_9_gram34_run0 :=
  box27641_9_gram34_run0_eq

def box27641_9_gram34 : Tree 12 := .close 14 0x619565a491a461a4a194a96496a154a1a691a6519641a195a1946591
private theorem box27641_9_gram34_checked : box27641_9_gram34.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram34_run (by decide +kernel)

private def box27641_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram33_right.bind (run row27641Orientation.signs 9 0x71837598739897a84031819396b143919031))).map Grid.toRows)
private def box27641_9_gram35_run0 : Option (Grid 12) := box27641_9_gram35_run0Rows.map Grid.ofRows
private theorem box27641_9_gram35_run0_eq : (box27641_9_gram33_right.bind (run row27641Orientation.signs 9 0x71837598739897a84031819396b143919031)) = box27641_9_gram35_run0 := by decide +kernel

private theorem box27641_9_gram35_run : box27641_9_gram33_right.bind (run row27641Orientation.signs 9 0x71837598739897a84031819396b143919031) = box27641_9_gram35_run0 :=
  box27641_9_gram35_run0_eq

private def box27641_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram35_run0 0 0 5 9 (-43597959896895) false).map Grid.toRows)
private def box27641_9_gram35_left : Option (Grid 12) := box27641_9_gram35_leftRows.map Grid.ofRows
private theorem box27641_9_gram35_left_eq : splitChild? row27641Orientation.signs box27641_9_gram35_run0 0 0 5 9 (-43597959896895) false = box27641_9_gram35_left := by decide +kernel

private def box27641_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram35_run0 0 0 5 9 (-43597959896895) true).map Grid.toRows)
private def box27641_9_gram35_right : Option (Grid 12) := box27641_9_gram35_rightRows.map Grid.ofRows
private theorem box27641_9_gram35_right_eq : splitChild? row27641Orientation.signs box27641_9_gram35_run0 0 0 5 9 (-43597959896895) true = box27641_9_gram35_right := by decide +kernel

private def box27641_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram35_left.bind (run row27641Orientation.signs 13 0x7183739897a886b1a051a84186b97598b895b195a19585935091))).map Grid.toRows)
private def box27641_9_gram36_run0 : Option (Grid 12) := box27641_9_gram36_run0Rows.map Grid.ofRows
private theorem box27641_9_gram36_run0_eq : (box27641_9_gram35_left.bind (run row27641Orientation.signs 13 0x7183739897a886b1a051a84186b97598b895b195a19585935091)) = box27641_9_gram36_run0 := by decide +kernel

private theorem box27641_9_gram36_run : box27641_9_gram35_left.bind (run row27641Orientation.signs 13 0x7183739897a886b1a051a84186b97598b895b195a19585935091) = box27641_9_gram36_run0 :=
  box27641_9_gram36_run0_eq

private def box27641_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram36_run0 0 0 1 9 (110237846303420) false).map Grid.toRows)
private def box27641_9_gram36_left : Option (Grid 12) := box27641_9_gram36_leftRows.map Grid.ofRows
private theorem box27641_9_gram36_left_eq : splitChild? row27641Orientation.signs box27641_9_gram36_run0 0 0 1 9 (110237846303420) false = box27641_9_gram36_left := by decide +kernel

private def box27641_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram36_run0 0 0 1 9 (110237846303420) true).map Grid.toRows)
private def box27641_9_gram36_right : Option (Grid 12) := box27641_9_gram36_rightRows.map Grid.ofRows
private theorem box27641_9_gram36_right_eq : splitChild? row27641Orientation.signs box27641_9_gram36_run0 0 0 1 9 (110237846303420) true = box27641_9_gram36_right := by decide +kernel

private def box27641_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram36_left.bind (run row27641Orientation.signs 19 0x109880a7a897a087a09570957062a89180919781768171a5a195a19460948193869150919031))).map Grid.toRows)
private def box27641_9_gram37_run0 : Option (Grid 12) := box27641_9_gram37_run0Rows.map Grid.ofRows
private theorem box27641_9_gram37_run0_eq : (box27641_9_gram36_left.bind (run row27641Orientation.signs 19 0x109880a7a897a087a09570957062a89180919781768171a5a195a19460948193869150919031)) = box27641_9_gram37_run0 := by decide +kernel

private theorem box27641_9_gram37_run : box27641_9_gram36_left.bind (run row27641Orientation.signs 19 0x109880a7a897a087a09570957062a89180919781768171a5a195a19460948193869150919031) = box27641_9_gram37_run0 :=
  box27641_9_gram37_run0_eq

def box27641_9_gram37 : Tree 12 := .close 19 0x109880a7a897a087a09570957062a89180919781768171a5a195a19460948193869150919031
private theorem box27641_9_gram37_checked : box27641_9_gram37.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram37_run (by decide +kernel)

private def box27641_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram36_right.bind (run row27641Orientation.signs 32 0x907575a3975370627681a341534175a97598a3987398a897a987a18771a560949654719386b1869154919781a84185414031549086b9759871a5b195a19584938193719396b18591439150919031))).map Grid.toRows)
private def box27641_9_gram38_run0 : Option (Grid 12) := box27641_9_gram38_run0Rows.map Grid.ofRows
private theorem box27641_9_gram38_run0_eq : (box27641_9_gram36_right.bind (run row27641Orientation.signs 32 0x907575a3975370627681a341534175a97598a3987398a897a987a18771a560949654719386b1869154919781a84185414031549086b9759871a5b195a19584938193719396b18591439150919031)) = box27641_9_gram38_run0 := by decide +kernel

private def box27641_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram38_run0.bind (run row27641Orientation.signs 7 0x907575a3975370627681a3415341))).map Grid.toRows)
private def box27641_9_gram38_run32 : Option (Grid 12) := box27641_9_gram38_run32Rows.map Grid.ofRows
private theorem box27641_9_gram38_run32_eq : (box27641_9_gram38_run0.bind (run row27641Orientation.signs 7 0x907575a3975370627681a3415341)) = box27641_9_gram38_run32 := by decide +kernel

private theorem box27641_9_gram38_run : box27641_9_gram36_right.bind (run row27641Orientation.signs 39 0x907575a3975370627681a341534175a97598a3987398a897a987a18771a560949654719386b1869154919781a84185414031549086b9759871a5b195a19584938193719396b18591439150919031) = box27641_9_gram38_run32 :=
  run_from_eq row27641Orientation.signs 32 7 0x907575a3975370627681a341534175a97598a3987398a897a987a18771a560949654719386b1869154919781a84185414031549086b9759871a5b195a19584938193719396b18591439150919031 box27641_9_gram38_run0_eq (box27641_9_gram38_run32_eq)

def box27641_9_gram38 : Tree 12 := .close 39 0x907575a3975370627681a341534175a97598a3987398a897a987a18771a560949654719386b1869154919781a84185414031549086b9759871a5b195a19584938193719396b18591439150919031
private theorem box27641_9_gram38_checked : box27641_9_gram38.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram38_run (by decide +kernel)

def box27641_9_gram36 : Tree 12 := .split 13 0x7183739897a886b1a051a84186b97598b895b195a19585935091 1 9 (110237846303420) box27641_9_gram37 box27641_9_gram38
private theorem box27641_9_gram36_checked : box27641_9_gram36.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram36_run box27641_9_gram36_left_eq box27641_9_gram36_right_eq box27641_9_gram37_checked box27641_9_gram38_checked

private def box27641_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram35_right.bind (run row27641Orientation.signs 32 0x7062763170316350739897a571a5739563956094618465b37193718386a150616350631086b975a975987398a89796b5739565a4639460948593a69154919781a65160515341549071a5b895a1955091))).map Grid.toRows)
private def box27641_9_gram39_run0 : Option (Grid 12) := box27641_9_gram39_run0Rows.map Grid.ofRows
private theorem box27641_9_gram39_run0_eq : (box27641_9_gram35_right.bind (run row27641Orientation.signs 32 0x7062763170316350739897a571a5739563956094618465b37193718386a150616350631086b975a975987398a89796b5739565a4639460948593a69154919781a65160515341549071a5b895a1955091)) = box27641_9_gram39_run0 := by decide +kernel

private def box27641_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram39_run0.bind (run row27641Orientation.signs 8 0x7062763170316350739897a571a57395))).map Grid.toRows)
private def box27641_9_gram39_run32 : Option (Grid 12) := box27641_9_gram39_run32Rows.map Grid.ofRows
private theorem box27641_9_gram39_run32_eq : (box27641_9_gram39_run0.bind (run row27641Orientation.signs 8 0x7062763170316350739897a571a57395)) = box27641_9_gram39_run32 := by decide +kernel

private theorem box27641_9_gram39_run : box27641_9_gram35_right.bind (run row27641Orientation.signs 40 0x7062763170316350739897a571a5739563956094618465b37193718386a150616350631086b975a975987398a89796b5739565a4639460948593a69154919781a65160515341549071a5b895a1955091) = box27641_9_gram39_run32 :=
  run_from_eq row27641Orientation.signs 32 8 0x7062763170316350739897a571a5739563956094618465b37193718386a150616350631086b975a975987398a89796b5739565a4639460948593a69154919781a65160515341549071a5b895a1955091 box27641_9_gram39_run0_eq (box27641_9_gram39_run32_eq)

def box27641_9_gram39 : Tree 12 := .close 40 0x7062763170316350739897a571a5739563956094618465b37193718386a150616350631086b975a975987398a89796b5739565a4639460948593a69154919781a65160515341549071a5b895a1955091
private theorem box27641_9_gram39_checked : box27641_9_gram39.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram39_run (by decide +kernel)

def box27641_9_gram35 : Tree 12 := .split 9 0x71837598739897a84031819396b143919031 5 9 (-43597959896895) box27641_9_gram36 box27641_9_gram39
private theorem box27641_9_gram35_checked : box27641_9_gram35.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram35_run box27641_9_gram35_left_eq box27641_9_gram35_right_eq box27641_9_gram36_checked box27641_9_gram39_checked

def box27641_9_gram33 : Tree 12 := .split 1 0x8593 1 9 (90999953987706) box27641_9_gram34 box27641_9_gram35
private theorem box27641_9_gram33_checked : box27641_9_gram33.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram33_run box27641_9_gram33_left_eq box27641_9_gram33_right_eq box27641_9_gram34_checked box27641_9_gram35_checked

def box27641_9_gram9 : Tree 12 := .split 1 0xa194 5 9 (-63878512931875) box27641_9_gram10 box27641_9_gram33
theorem box27641_9_gram9_checked : box27641_9_gram9.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram9_run box27641_9_gram9_left_eq box27641_9_gram9_right_eq box27641_9_gram10_checked box27641_9_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
