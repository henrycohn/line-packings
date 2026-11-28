module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2778_run : box27686_29_gram2777_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2777_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2777_left

private def box27686_29_gram2778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2777_left 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2778_left : Option (Grid 12) := box27686_29_gram2778_leftRows.map Grid.ofRows
private theorem box27686_29_gram2778_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2777_left 0 0 1 7 (-62419363790849) false = box27686_29_gram2778_left := by decide +kernel

private def box27686_29_gram2778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2777_left 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2778_right : Option (Grid 12) := box27686_29_gram2778_rightRows.map Grid.ofRows
private theorem box27686_29_gram2778_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2777_left 0 0 1 7 (-62419363790849) true = box27686_29_gram2778_right := by decide +kernel

private def box27686_29_gram2779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2778_left.bind (run row27686Orientation.signs 15 0x4031984084a787a380a3a073504375a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_29_gram2779_run0 : Option (Grid 12) := box27686_29_gram2779_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2779_run0_eq : (box27686_29_gram2778_left.bind (run row27686Orientation.signs 15 0x4031984084a787a380a3a073504375a154a1a471a3716371437132717031)) = box27686_29_gram2779_run0 := by decide +kernel

private theorem box27686_29_gram2779_run : box27686_29_gram2778_left.bind (run row27686Orientation.signs 15 0x4031984084a787a380a3a073504375a154a1a471a3716371437132717031) = box27686_29_gram2779_run0 :=
  box27686_29_gram2779_run0_eq

private def box27686_29_gram2779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2779_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2779_left : Option (Grid 12) := box27686_29_gram2779_leftRows.map Grid.ofRows
private theorem box27686_29_gram2779_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2779_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2779_left := by decide +kernel

private def box27686_29_gram2779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2779_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2779_right : Option (Grid 12) := box27686_29_gram2779_rightRows.map Grid.ofRows
private theorem box27686_29_gram2779_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2779_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2779_right := by decide +kernel

private def box27686_29_gram2780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2779_left.bind (run row27686Orientation.signs 19 0x63729840849381932173914340313270984043a78493807376536372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2780_run0 : Option (Grid 12) := box27686_29_gram2780_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2780_run0_eq : (box27686_29_gram2779_left.bind (run row27686Orientation.signs 19 0x63729840849381932173914340313270984043a78493807376536372a3715371437170313270)) = box27686_29_gram2780_run0 := by decide +kernel

private theorem box27686_29_gram2780_run : box27686_29_gram2779_left.bind (run row27686Orientation.signs 19 0x63729840849381932173914340313270984043a78493807376536372a3715371437170313270) = box27686_29_gram2780_run0 :=
  box27686_29_gram2780_run0_eq

private def box27686_29_gram2780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2780_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2780_left : Option (Grid 12) := box27686_29_gram2780_leftRows.map Grid.ofRows
private theorem box27686_29_gram2780_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2780_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2780_left := by decide +kernel

private def box27686_29_gram2780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2780_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2780_right : Option (Grid 12) := box27686_29_gram2780_rightRows.map Grid.ofRows
private theorem box27686_29_gram2780_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2780_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2780_right := by decide +kernel

private def box27686_29_gram2781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2780_left.bind (run row27686Orientation.signs 32 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621862184a0a940984061a58493819352739173a6539143904363525371403184a082a021a0984043a7a6759783a27382735273a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2781_run0 : Option (Grid 12) := box27686_29_gram2781_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2781_run0_eq : (box27686_29_gram2780_left.bind (run row27686Orientation.signs 32 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621862184a0a940984061a58493819352739173a6539143904363525371403184a082a021a0984043a7a6759783a27382735273a073807387a175a1a471a371a051)) = box27686_29_gram2781_run0 := by decide +kernel

private def box27686_29_gram2781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2781_run0.bind (run row27686Orientation.signs 23 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621))).map Grid.toRows)
private def box27686_29_gram2781_run32 : Option (Grid 12) := box27686_29_gram2781_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2781_run32_eq : (box27686_29_gram2781_run0.bind (run row27686Orientation.signs 23 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621)) = box27686_29_gram2781_run32 := by decide +kernel

private theorem box27686_29_gram2781_run : box27686_29_gram2780_left.bind (run row27686Orientation.signs 55 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621862184a0a940984061a58493819352739173a6539143904363525371403184a082a021a0984043a7a6759783a27382735273a073807387a175a1a471a371a051) = box27686_29_gram2781_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621862184a0a940984061a58493819352739173a6539143904363525371403184a082a021a0984043a7a6759783a27382735273a073807387a175a1a471a371a051 box27686_29_gram2781_run0_eq (box27686_29_gram2781_run32_eq)

def box27686_29_gram2781 : Tree 12 := .close 55 0x98b69675957197318621762182a021a0984086b996b861a5917496a39783827380737653635287a1a0515031a621862184a0a940984061a58493819352739173a6539143904363525371403184a082a021a0984043a7a6759783a27382735273a073807387a175a1a471a371a051
private theorem box27686_29_gram2781_checked : box27686_29_gram2781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2780_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2781_run (by decide +kernel)

private def box27686_29_gram2782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2780_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896758675617596a39783827387a185a19571854186217621974061a584938193a653765398439143904363525371403184a021a0a94043a7a6759783a27382735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2782_run0 : Option (Grid 12) := box27686_29_gram2782_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2782_run0_eq : (box27686_29_gram2780_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896758675617596a39783827387a185a19571854186217621974061a584938193a653765398439143904363525371403184a021a0a94043a7a6759783a27382735273a073807387a175a154a1a471a371a051)) = box27686_29_gram2782_run0 := by decide +kernel

private def box27686_29_gram2782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2782_run0.bind (run row27686Orientation.signs 13 0x8162826186b996b896758675617596a39783827387a185a19571))).map Grid.toRows)
private def box27686_29_gram2782_run32 : Option (Grid 12) := box27686_29_gram2782_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2782_run32_eq : (box27686_29_gram2782_run0.bind (run row27686Orientation.signs 13 0x8162826186b996b896758675617596a39783827387a185a19571)) = box27686_29_gram2782_run32 := by decide +kernel

private theorem box27686_29_gram2782_run : box27686_29_gram2780_right.bind (run row27686Orientation.signs 45 0x8162826186b996b896758675617596a39783827387a185a19571854186217621974061a584938193a653765398439143904363525371403184a021a0a94043a7a6759783a27382735273a073807387a175a154a1a471a371a051) = box27686_29_gram2782_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8162826186b996b896758675617596a39783827387a185a19571854186217621974061a584938193a653765398439143904363525371403184a021a0a94043a7a6759783a27382735273a073807387a175a154a1a471a371a051 box27686_29_gram2782_run0_eq (box27686_29_gram2782_run32_eq)

def box27686_29_gram2782 : Tree 12 := .close 45 0x8162826186b996b896758675617596a39783827387a185a19571854186217621974061a584938193a653765398439143904363525371403184a021a0a94043a7a6759783a27382735273a073807387a175a154a1a471a371a051
private theorem box27686_29_gram2782_checked : box27686_29_gram2782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2780_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2782_run (by decide +kernel)

def box27686_29_gram2780 : Tree 12 := .split 19 0x63729840849381932173914340313270984043a78493807376536372a3715371437170313270 1 10 (124953344986881) box27686_29_gram2781 box27686_29_gram2782
private theorem box27686_29_gram2780_checked : box27686_29_gram2780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2779_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2780_run box27686_29_gram2780_left_eq box27686_29_gram2780_right_eq box27686_29_gram2781_checked box27686_29_gram2782_checked

private def box27686_29_gram2783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2779_right.bind (run row27686Orientation.signs 23 0x637284a0849381938073914332709840213043a787a38493a0738073975376536372a37153714371327170313270))).map Grid.toRows)
private def box27686_29_gram2783_run0 : Option (Grid 12) := box27686_29_gram2783_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2783_run0_eq : (box27686_29_gram2779_right.bind (run row27686Orientation.signs 23 0x637284a0849381938073914332709840213043a787a38493a0738073975376536372a37153714371327170313270)) = box27686_29_gram2783_run0 := by decide +kernel

private theorem box27686_29_gram2783_run : box27686_29_gram2779_right.bind (run row27686Orientation.signs 23 0x637284a0849381938073914332709840213043a787a38493a0738073975376536372a37153714371327170313270) = box27686_29_gram2783_run0 :=
  box27686_29_gram2783_run0_eq

private def box27686_29_gram2783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2783_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2783_left : Option (Grid 12) := box27686_29_gram2783_leftRows.map Grid.ofRows
private theorem box27686_29_gram2783_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2783_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2783_left := by decide +kernel

private def box27686_29_gram2783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2783_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2783_right : Option (Grid 12) := box27686_29_gram2783_rightRows.map Grid.ofRows
private theorem box27686_29_gram2783_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2783_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2783_right := by decide +kernel

private def box27686_29_gram2784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2783_left.bind (run row27686Orientation.signs 32 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a0738073984387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2784_run0 : Option (Grid 12) := box27686_29_gram2784_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2784_run0_eq : (box27686_29_gram2783_left.bind (run row27686Orientation.signs 32 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a0738073984387a175a154a1a471a371a051)) = box27686_29_gram2784_run0 := by decide +kernel

private def box27686_29_gram2784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2784_run0.bind (run row27686Orientation.signs 18 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270))).map Grid.toRows)
private def box27686_29_gram2784_run32 : Option (Grid 12) := box27686_29_gram2784_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2784_run32_eq : (box27686_29_gram2784_run0.bind (run row27686Orientation.signs 18 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270)) = box27686_29_gram2784_run32 := by decide +kernel

private theorem box27686_29_gram2784_run : box27686_29_gram2783_left.bind (run row27686Orientation.signs 50 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a0738073984387a175a154a1a471a371a051) = box27686_29_gram2784_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a0738073984387a175a154a1a471a371a051 box27686_29_gram2784_run0_eq (box27686_29_gram2784_run32_eq)

def box27686_29_gram2784 : Tree 12 := .close 50 0x8162826186b996b896758675617596a3978385738273635287a185a19571862176213270974061a581938573a65376539843954391436352957153717051403184a082a021a0a94043a7a6759783a2735273a0738073984387a175a154a1a471a371a051
private theorem box27686_29_gram2784_checked : box27686_29_gram2784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2783_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2784_run (by decide +kernel)

private def box27686_29_gram2785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2783_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b8967586756175978382738073984387a185a195718621762184a082a03270974061a5819385738073a653765398439143635253717051403121a043a787a3a2735273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2785_run0 : Option (Grid 12) := box27686_29_gram2785_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2785_run0_eq : (box27686_29_gram2783_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b8967586756175978382738073984387a185a195718621762184a082a03270974061a5819385738073a653765398439143635253717051403121a043a787a3a2735273a07375a1a471a371a051)) = box27686_29_gram2785_run0 := by decide +kernel

private def box27686_29_gram2785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2785_run0.bind (run row27686Orientation.signs 13 0x6082607276816081826186b996b8967586756175978382738073))).map Grid.toRows)
private def box27686_29_gram2785_run32 : Option (Grid 12) := box27686_29_gram2785_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2785_run32_eq : (box27686_29_gram2785_run0.bind (run row27686Orientation.signs 13 0x6082607276816081826186b996b8967586756175978382738073)) = box27686_29_gram2785_run32 := by decide +kernel

private theorem box27686_29_gram2785_run : box27686_29_gram2783_right.bind (run row27686Orientation.signs 45 0x6082607276816081826186b996b8967586756175978382738073984387a185a195718621762184a082a03270974061a5819385738073a653765398439143635253717051403121a043a787a3a2735273a07375a1a471a371a051) = box27686_29_gram2785_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6082607276816081826186b996b8967586756175978382738073984387a185a195718621762184a082a03270974061a5819385738073a653765398439143635253717051403121a043a787a3a2735273a07375a1a471a371a051 box27686_29_gram2785_run0_eq (box27686_29_gram2785_run32_eq)

def box27686_29_gram2785 : Tree 12 := .close 45 0x6082607276816081826186b996b8967586756175978382738073984387a185a195718621762184a082a03270974061a5819385738073a653765398439143635253717051403121a043a787a3a2735273a07375a1a471a371a051
private theorem box27686_29_gram2785_checked : box27686_29_gram2785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2783_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2785_run (by decide +kernel)

def box27686_29_gram2783 : Tree 12 := .split 23 0x637284a0849381938073914332709840213043a787a38493a0738073975376536372a37153714371327170313270 1 10 (124953344986881) box27686_29_gram2784 box27686_29_gram2785
private theorem box27686_29_gram2783_checked : box27686_29_gram2783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2779_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2783_run box27686_29_gram2783_left_eq box27686_29_gram2783_right_eq box27686_29_gram2784_checked box27686_29_gram2785_checked

def box27686_29_gram2779 : Tree 12 := .split 15 0x4031984084a787a380a3a073504375a154a1a471a3716371437132717031 3 7 (85988642750899) box27686_29_gram2780 box27686_29_gram2783
private theorem box27686_29_gram2779_checked : box27686_29_gram2779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2778_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2779_run box27686_29_gram2779_left_eq box27686_29_gram2779_right_eq box27686_29_gram2780_checked box27686_29_gram2783_checked

private def box27686_29_gram2786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2778_right.bind (run row27686Orientation.signs 8 0x403143a787a3507375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2786_run0 : Option (Grid 12) := box27686_29_gram2786_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2786_run0_eq : (box27686_29_gram2778_right.bind (run row27686Orientation.signs 8 0x403143a787a3507375a1a471a3717031)) = box27686_29_gram2786_run0 := by decide +kernel

private theorem box27686_29_gram2786_run : box27686_29_gram2778_right.bind (run row27686Orientation.signs 8 0x403143a787a3507375a1a471a3717031) = box27686_29_gram2786_run0 :=
  box27686_29_gram2786_run0_eq

private def box27686_29_gram2786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2786_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2786_left : Option (Grid 12) := box27686_29_gram2786_leftRows.map Grid.ofRows
private theorem box27686_29_gram2786_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2786_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2786_left := by decide +kernel

private def box27686_29_gram2786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2786_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2786_right : Option (Grid 12) := box27686_29_gram2786_rightRows.map Grid.ofRows
private theorem box27686_29_gram2786_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2786_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2786_right := by decide +kernel

private def box27686_29_gram2787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2786_left.bind (run row27686Orientation.signs 20 0x819321739143637284a032a03270984084a743a787a3a073807376536372a072a371537170313270))).map Grid.toRows)
private def box27686_29_gram2787_run0 : Option (Grid 12) := box27686_29_gram2787_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2787_run0_eq : (box27686_29_gram2786_left.bind (run row27686Orientation.signs 20 0x819321739143637284a032a03270984084a743a787a3a073807376536372a072a371537170313270)) = box27686_29_gram2787_run0 := by decide +kernel

private theorem box27686_29_gram2787_run : box27686_29_gram2786_left.bind (run row27686Orientation.signs 20 0x819321739143637284a032a03270984084a743a787a3a073807376536372a072a371537170313270) = box27686_29_gram2787_run0 :=
  box27686_29_gram2787_run0_eq

private def box27686_29_gram2787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2787_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2787_left : Option (Grid 12) := box27686_29_gram2787_leftRows.map Grid.ofRows
private theorem box27686_29_gram2787_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2787_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2787_left := by decide +kernel

private def box27686_29_gram2787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2787_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2787_right : Option (Grid 12) := box27686_29_gram2787_rightRows.map Grid.ofRows
private theorem box27686_29_gram2787_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2787_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2787_right := by decide +kernel

private def box27686_29_gram2788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2787_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617595718621762121a0984096b861a59783827380737653984387a184a1a051954197315031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2788_run0 : Option (Grid 12) := box27686_29_gram2788_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2788_run0_eq : (box27686_29_gram2787_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617595718621762121a0984096b861a59783827380737653984387a184a1a051954197315031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a154a182a1a471a371)) = box27686_29_gram2788_run0 := by decide +kernel

private def box27686_29_gram2788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2788_run0.bind (run row27686Orientation.signs 15 0x862186b996b898b69675617595718621762121a0984096b861a597838273))).map Grid.toRows)
private def box27686_29_gram2788_run32 : Option (Grid 12) := box27686_29_gram2788_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2788_run32_eq : (box27686_29_gram2788_run0.bind (run row27686Orientation.signs 15 0x862186b996b898b69675617595718621762121a0984096b861a597838273)) = box27686_29_gram2788_run32 := by decide +kernel

private theorem box27686_29_gram2788_run : box27686_29_gram2787_left.bind (run row27686Orientation.signs 47 0x862186b996b898b69675617595718621762121a0984096b861a59783827380737653984387a184a1a051954197315031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a154a182a1a471a371) = box27686_29_gram2788_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x862186b996b898b69675617595718621762121a0984096b861a59783827380737653984387a184a1a051954197315031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a154a182a1a471a371 box27686_29_gram2788_run0_eq (box27686_29_gram2788_run32_eq)

def box27686_29_gram2788 : Tree 12 := .close 47 0x862186b996b898b69675617595718621762121a0984096b861a59783827380737653984387a184a1a051954197315031a621862161a584938193a2738273a6539143904363525371403132a043a75273a07387a175a154a182a1a471a371
private theorem box27686_29_gram2788_checked : box27686_29_gram2788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2787_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2788_run (by decide +kernel)

private def box27686_29_gram2789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2787_right.bind (run row27686Orientation.signs 32 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a58273765387a19571a0519741954197315031a62161a58193a273a653984391439043635284715371403132a0984043a75273a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2789_run0 : Option (Grid 12) := box27686_29_gram2789_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2789_run0_eq : (box27686_29_gram2787_right.bind (run row27686Orientation.signs 32 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a58273765387a19571a0519741954197315031a62161a58193a273a653984391439043635284715371403132a0984043a75273a07387a175a154a182a1a471a371)) = box27686_29_gram2789_run0 := by decide +kernel

private def box27686_29_gram2789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2789_run0.bind (run row27686Orientation.signs 15 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a5))).map Grid.toRows)
private def box27686_29_gram2789_run32 : Option (Grid 12) := box27686_29_gram2789_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2789_run32_eq : (box27686_29_gram2789_run0.bind (run row27686Orientation.signs 15 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a5)) = box27686_29_gram2789_run32 := by decide +kernel

private theorem box27686_29_gram2789_run : box27686_29_gram2787_right.bind (run row27686Orientation.signs 47 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a58273765387a19571a0519741954197315031a62161a58193a273a653984391439043635284715371403132a0984043a75273a07387a175a154a182a1a471a371) = box27686_29_gram2789_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a58273765387a19571a0519741954197315031a62161a58193a273a653984391439043635284715371403132a0984043a75273a07387a175a154a182a1a471a371 box27686_29_gram2789_run0_eq (box27686_29_gram2789_run32_eq)

def box27686_29_gram2789 : Tree 12 := .close 47 0x826121a086b996b89675617598a3a27382738621762132a021a0a94061a58273765387a19571a0519741954197315031a62161a58193a273a653984391439043635284715371403132a0984043a75273a07387a175a154a182a1a471a371
private theorem box27686_29_gram2789_checked : box27686_29_gram2789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2787_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2789_run (by decide +kernel)

def box27686_29_gram2787 : Tree 12 := .split 20 0x819321739143637284a032a03270984084a743a787a3a073807376536372a072a371537170313270 1 10 (124953344986881) box27686_29_gram2788 box27686_29_gram2789
private theorem box27686_29_gram2787_checked : box27686_29_gram2787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2786_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2787_run box27686_29_gram2787_left_eq box27686_29_gram2787_right_eq box27686_29_gram2788_checked box27686_29_gram2789_checked

private def box27686_29_gram2790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2786_right.bind (run row27686Orientation.signs 12 0x637276536372327084a787a32173a3715371327170313270))).map Grid.toRows)
private def box27686_29_gram2790_run0 : Option (Grid 12) := box27686_29_gram2790_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2790_run0_eq : (box27686_29_gram2786_right.bind (run row27686Orientation.signs 12 0x637276536372327084a787a32173a3715371327170313270)) = box27686_29_gram2790_run0 := by decide +kernel

private theorem box27686_29_gram2790_run : box27686_29_gram2786_right.bind (run row27686Orientation.signs 12 0x637276536372327084a787a32173a3715371327170313270) = box27686_29_gram2790_run0 :=
  box27686_29_gram2790_run0_eq

private def box27686_29_gram2790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2790_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2790_left : Option (Grid 12) := box27686_29_gram2790_leftRows.map Grid.ofRows
private theorem box27686_29_gram2790_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2790_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2790_left := by decide +kernel

private def box27686_29_gram2790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2790_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2790_right : Option (Grid 12) := box27686_29_gram2790_rightRows.map Grid.ofRows
private theorem box27686_29_gram2790_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2790_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2790_right := by decide +kernel

private def box27686_29_gram2791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2790_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758621762121a061a5a2738273765398439571a62184a032a021a061a597838073a653635287a1a0519741954150318193a2735273914363725371403132a0984043a7a0738073765375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2791_run0 : Option (Grid 12) := box27686_29_gram2791_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2791_run0_eq : (box27686_29_gram2790_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758621762121a061a5a2738273765398439571a62184a032a021a061a597838073a653635287a1a0519741954150318193a2735273914363725371403132a0984043a7a0738073765375a154a182a1a471a371a051)) = box27686_29_gram2791_run0 := by decide +kernel

private def box27686_29_gram2791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2791_run0.bind (run row27686Orientation.signs 15 0x826186b996b8967561758621762121a061a5a2738273765398439571a621))).map Grid.toRows)
private def box27686_29_gram2791_run32 : Option (Grid 12) := box27686_29_gram2791_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2791_run32_eq : (box27686_29_gram2791_run0.bind (run row27686Orientation.signs 15 0x826186b996b8967561758621762121a061a5a2738273765398439571a621)) = box27686_29_gram2791_run32 := by decide +kernel

private theorem box27686_29_gram2791_run : box27686_29_gram2790_left.bind (run row27686Orientation.signs 47 0x826186b996b8967561758621762121a061a5a2738273765398439571a62184a032a021a061a597838073a653635287a1a0519741954150318193a2735273914363725371403132a0984043a7a0738073765375a154a182a1a471a371a051) = box27686_29_gram2791_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b8967561758621762121a061a5a2738273765398439571a62184a032a021a061a597838073a653635287a1a0519741954150318193a2735273914363725371403132a0984043a7a0738073765375a154a182a1a471a371a051 box27686_29_gram2791_run0_eq (box27686_29_gram2791_run32_eq)

def box27686_29_gram2791 : Tree 12 := .close 47 0x826186b996b8967561758621762121a061a5a2738273765398439571a62184a032a021a061a597838073a653635287a1a0519741954150318193a2735273914363725371403132a0984043a7a0738073765375a154a182a1a471a371a051
private theorem box27686_29_gram2791_checked : box27686_29_gram2791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2790_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2791_run (by decide +kernel)

private def box27686_29_gram2792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2790_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b89675617598a38621762121a0a94061a582739571a051974197315031a62121a061a58193a273a653765398439143904363525371403184a0984043a732a787a35273a073807375a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2792_run0 : Option (Grid 12) := box27686_29_gram2792_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2792_run0_eq : (box27686_29_gram2790_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b89675617598a38621762121a0a94061a582739571a051974197315031a62121a061a58193a273a653765398439143904363525371403184a0984043a732a787a35273a073807375a1a471a371a051)) = box27686_29_gram2792_run0 := by decide +kernel

private def box27686_29_gram2792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2792_run0.bind (run row27686Orientation.signs 15 0x60828072607276816081826186b996b89675617598a38621762121a0a940))).map Grid.toRows)
private def box27686_29_gram2792_run32 : Option (Grid 12) := box27686_29_gram2792_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2792_run32_eq : (box27686_29_gram2792_run0.bind (run row27686Orientation.signs 15 0x60828072607276816081826186b996b89675617598a38621762121a0a940)) = box27686_29_gram2792_run32 := by decide +kernel

private theorem box27686_29_gram2792_run : box27686_29_gram2790_right.bind (run row27686Orientation.signs 47 0x60828072607276816081826186b996b89675617598a38621762121a0a94061a582739571a051974197315031a62121a061a58193a273a653765398439143904363525371403184a0984043a732a787a35273a073807375a1a471a371a051) = box27686_29_gram2792_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x60828072607276816081826186b996b89675617598a38621762121a0a94061a582739571a051974197315031a62121a061a58193a273a653765398439143904363525371403184a0984043a732a787a35273a073807375a1a471a371a051 box27686_29_gram2792_run0_eq (box27686_29_gram2792_run32_eq)

def box27686_29_gram2792 : Tree 12 := .close 47 0x60828072607276816081826186b996b89675617598a38621762121a0a94061a582739571a051974197315031a62121a061a58193a273a653765398439143904363525371403184a0984043a732a787a35273a073807375a1a471a371a051
private theorem box27686_29_gram2792_checked : box27686_29_gram2792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2790_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2792_run (by decide +kernel)

def box27686_29_gram2790 : Tree 12 := .split 12 0x637276536372327084a787a32173a3715371327170313270 1 10 (124953344986881) box27686_29_gram2791 box27686_29_gram2792
private theorem box27686_29_gram2790_checked : box27686_29_gram2790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2786_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2790_run box27686_29_gram2790_left_eq box27686_29_gram2790_right_eq box27686_29_gram2791_checked box27686_29_gram2792_checked

def box27686_29_gram2786 : Tree 12 := .split 8 0x403143a787a3507375a1a471a3717031 3 7 (85988642750899) box27686_29_gram2787 box27686_29_gram2790
private theorem box27686_29_gram2786_checked : box27686_29_gram2786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2778_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2786_run box27686_29_gram2786_left_eq box27686_29_gram2786_right_eq box27686_29_gram2787_checked box27686_29_gram2790_checked

def box27686_29_gram2778 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2779 box27686_29_gram2786
theorem box27686_29_gram2778_checked : box27686_29_gram2778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2777_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2778_run box27686_29_gram2778_left_eq box27686_29_gram2778_right_eq box27686_29_gram2779_checked box27686_29_gram2786_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
