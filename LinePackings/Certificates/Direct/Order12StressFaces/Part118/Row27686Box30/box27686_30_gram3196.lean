module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram3196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3140_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_30_gram3196_run0 : Option (Grid 12) := box27686_30_gram3196_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3196_run0_eq : (box27686_30_gram3140_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_30_gram3196_run0 := by decide +kernel

private theorem box27686_30_gram3196_run : box27686_30_gram3140_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_30_gram3196_run0 :=
  box27686_30_gram3196_run0_eq

private def box27686_30_gram3196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3196_run0 0 0 3 7 (162587743698586) false).map Grid.toRows)
private def box27686_30_gram3196_left : Option (Grid 12) := box27686_30_gram3196_leftRows.map Grid.ofRows
private theorem box27686_30_gram3196_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3196_run0 0 0 3 7 (162587743698586) false = box27686_30_gram3196_left := by decide +kernel

private def box27686_30_gram3196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3196_run0 0 0 3 7 (162587743698586) true).map Grid.toRows)
private def box27686_30_gram3196_right : Option (Grid 12) := box27686_30_gram3196_rightRows.map Grid.ofRows
private theorem box27686_30_gram3196_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3196_run0 0 0 3 7 (162587743698586) true = box27686_30_gram3196_right := by decide +kernel

private theorem box27686_30_gram3197_run : box27686_30_gram3196_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3196_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3196_left

private def box27686_30_gram3197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3196_left 0 0 1 10 (164604697760379) false).map Grid.toRows)
private def box27686_30_gram3197_left : Option (Grid 12) := box27686_30_gram3197_leftRows.map Grid.ofRows
private theorem box27686_30_gram3197_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3196_left 0 0 1 10 (164604697760379) false = box27686_30_gram3197_left := by decide +kernel

private def box27686_30_gram3197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3196_left 0 0 1 10 (164604697760379) true).map Grid.toRows)
private def box27686_30_gram3197_right : Option (Grid 12) := box27686_30_gram3197_rightRows.map Grid.ofRows
private theorem box27686_30_gram3197_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3196_left 0 0 1 10 (164604697760379) true = box27686_30_gram3197_right := by decide +kernel

private theorem box27686_30_gram3198_run : box27686_30_gram3197_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3197_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3197_left

private def box27686_30_gram3198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3197_left 0 0 1 7 (-72906672768509) false).map Grid.toRows)
private def box27686_30_gram3198_left : Option (Grid 12) := box27686_30_gram3198_leftRows.map Grid.ofRows
private theorem box27686_30_gram3198_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3197_left 0 0 1 7 (-72906672768509) false = box27686_30_gram3198_left := by decide +kernel

private def box27686_30_gram3198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3197_left 0 0 1 7 (-72906672768509) true).map Grid.toRows)
private def box27686_30_gram3198_right : Option (Grid 12) := box27686_30_gram3198_rightRows.map Grid.ofRows
private theorem box27686_30_gram3198_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3197_left 0 0 1 7 (-72906672768509) true = box27686_30_gram3198_right := by decide +kernel

private def box27686_30_gram3199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3198_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_30_gram3199_run0 : Option (Grid 12) := box27686_30_gram3199_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3199_run0_eq : (box27686_30_gram3198_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_30_gram3199_run0 := by decide +kernel

private theorem box27686_30_gram3199_run : box27686_30_gram3198_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_30_gram3199_run0 :=
  box27686_30_gram3199_run0_eq

def box27686_30_gram3199 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_30_gram3199_checked : box27686_30_gram3199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3198_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3199_run (by decide +kernel)

private theorem box27686_30_gram3200_run : box27686_30_gram3198_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3198_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3198_right

private def box27686_30_gram3200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3198_right 0 0 3 7 (139124545699893) false).map Grid.toRows)
private def box27686_30_gram3200_left : Option (Grid 12) := box27686_30_gram3200_leftRows.map Grid.ofRows
private theorem box27686_30_gram3200_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3198_right 0 0 3 7 (139124545699893) false = box27686_30_gram3200_left := by decide +kernel

private def box27686_30_gram3200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3198_right 0 0 3 7 (139124545699893) true).map Grid.toRows)
private def box27686_30_gram3200_right : Option (Grid 12) := box27686_30_gram3200_rightRows.map Grid.ofRows
private theorem box27686_30_gram3200_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3198_right 0 0 3 7 (139124545699893) true = box27686_30_gram3200_right := by decide +kernel

private def box27686_30_gram3201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3200_left.bind (run row27686Orientation.signs 2 0x43a7a273))).map Grid.toRows)
private def box27686_30_gram3201_run0 : Option (Grid 12) := box27686_30_gram3201_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3201_run0_eq : (box27686_30_gram3200_left.bind (run row27686Orientation.signs 2 0x43a7a273)) = box27686_30_gram3201_run0 := by decide +kernel

private theorem box27686_30_gram3201_run : box27686_30_gram3200_left.bind (run row27686Orientation.signs 2 0x43a7a273) = box27686_30_gram3201_run0 :=
  box27686_30_gram3201_run0_eq

private def box27686_30_gram3201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3201_run0 0 0 1 10 (142149976792583) false).map Grid.toRows)
private def box27686_30_gram3201_left : Option (Grid 12) := box27686_30_gram3201_leftRows.map Grid.ofRows
private theorem box27686_30_gram3201_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3201_run0 0 0 1 10 (142149976792583) false = box27686_30_gram3201_left := by decide +kernel

private def box27686_30_gram3201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3201_run0 0 0 1 10 (142149976792583) true).map Grid.toRows)
private def box27686_30_gram3201_right : Option (Grid 12) := box27686_30_gram3201_rightRows.map Grid.ofRows
private theorem box27686_30_gram3201_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3201_run0 0 0 1 10 (142149976792583) true = box27686_30_gram3201_right := by decide +kernel

private theorem box27686_30_gram3202_run : box27686_30_gram3201_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3201_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3201_left

private def box27686_30_gram3202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3201_left 0 0 1 7 (-51391522361056) false).map Grid.toRows)
private def box27686_30_gram3202_left : Option (Grid 12) := box27686_30_gram3202_leftRows.map Grid.ofRows
private theorem box27686_30_gram3202_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3201_left 0 0 1 7 (-51391522361056) false = box27686_30_gram3202_left := by decide +kernel

private def box27686_30_gram3202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3201_left 0 0 1 7 (-51391522361056) true).map Grid.toRows)
private def box27686_30_gram3202_right : Option (Grid 12) := box27686_30_gram3202_rightRows.map Grid.ofRows
private theorem box27686_30_gram3202_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3201_left 0 0 1 7 (-51391522361056) true = box27686_30_gram3202_right := by decide +kernel

private def box27686_30_gram3203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3202_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_30_gram3203_run0 : Option (Grid 12) := box27686_30_gram3203_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3203_run0_eq : (box27686_30_gram3202_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_30_gram3203_run0 := by decide +kernel

private theorem box27686_30_gram3203_run : box27686_30_gram3202_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_30_gram3203_run0 :=
  box27686_30_gram3203_run0_eq

def box27686_30_gram3203 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_30_gram3203_checked : box27686_30_gram3203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3202_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3203_run (by decide +kernel)

private def box27686_30_gram3204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3202_right.bind (run row27686Orientation.signs 5 0x3210213032a775a1a371))).map Grid.toRows)
private def box27686_30_gram3204_run0 : Option (Grid 12) := box27686_30_gram3204_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3204_run0_eq : (box27686_30_gram3202_right.bind (run row27686Orientation.signs 5 0x3210213032a775a1a371)) = box27686_30_gram3204_run0 := by decide +kernel

private theorem box27686_30_gram3204_run : box27686_30_gram3202_right.bind (run row27686Orientation.signs 5 0x3210213032a775a1a371) = box27686_30_gram3204_run0 :=
  box27686_30_gram3204_run0_eq

private def box27686_30_gram3204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3204_run0 0 0 3 7 (127392946700546) false).map Grid.toRows)
private def box27686_30_gram3204_left : Option (Grid 12) := box27686_30_gram3204_leftRows.map Grid.ofRows
private theorem box27686_30_gram3204_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3204_run0 0 0 3 7 (127392946700546) false = box27686_30_gram3204_left := by decide +kernel

private def box27686_30_gram3204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3204_run0 0 0 3 7 (127392946700546) true).map Grid.toRows)
private def box27686_30_gram3204_right : Option (Grid 12) := box27686_30_gram3204_rightRows.map Grid.ofRows
private theorem box27686_30_gram3204_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3204_run0 0 0 3 7 (127392946700546) true = box27686_30_gram3204_right := by decide +kernel

private def box27686_30_gram3205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3204_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371))).map Grid.toRows)
private def box27686_30_gram3205_run0 : Option (Grid 12) := box27686_30_gram3205_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3205_run0_eq : (box27686_30_gram3204_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371)) = box27686_30_gram3205_run0 := by decide +kernel

private theorem box27686_30_gram3205_run : box27686_30_gram3204_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371) = box27686_30_gram3205_run0 :=
  box27686_30_gram3205_run0_eq

private def box27686_30_gram3205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3205_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram3205_left : Option (Grid 12) := box27686_30_gram3205_leftRows.map Grid.ofRows
private theorem box27686_30_gram3205_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3205_run0 0 0 1 10 (130922616308685) false = box27686_30_gram3205_left := by decide +kernel

private def box27686_30_gram3205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3205_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram3205_right : Option (Grid 12) := box27686_30_gram3205_rightRows.map Grid.ofRows
private theorem box27686_30_gram3205_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3205_run0 0 0 1 10 (130922616308685) true = box27686_30_gram3205_right := by decide +kernel

private theorem box27686_30_gram3206_run : box27686_30_gram3205_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram3205_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram3205_left

private def box27686_30_gram3206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3205_left 0 0 1 7 (-40633947157329) false).map Grid.toRows)
private def box27686_30_gram3206_left : Option (Grid 12) := box27686_30_gram3206_leftRows.map Grid.ofRows
private theorem box27686_30_gram3206_left_eq : splitChild? row27686Orientation.signs box27686_30_gram3205_left 0 0 1 7 (-40633947157329) false = box27686_30_gram3206_left := by decide +kernel

private def box27686_30_gram3206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram3205_left 0 0 1 7 (-40633947157329) true).map Grid.toRows)
private def box27686_30_gram3206_right : Option (Grid 12) := box27686_30_gram3206_rightRows.map Grid.ofRows
private theorem box27686_30_gram3206_right_eq : splitChild? row27686Orientation.signs box27686_30_gram3205_left 0 0 1 7 (-40633947157329) true = box27686_30_gram3206_right := by decide +kernel

private def box27686_30_gram3207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3206_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372a2714351a051405195415031762182a02130321076539143615254715371a2715271a0515431523182302130632032a78073507375a1a471a371437175317031))).map Grid.toRows)
private def box27686_30_gram3207_run0 : Option (Grid 12) := box27686_30_gram3207_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3207_run0_eq : (box27686_30_gram3206_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372a2714351a051405195415031762182a02130321076539143615254715371a2715271a0515431523182302130632032a78073507375a1a471a371437175317031)) = box27686_30_gram3207_run0 := by decide +kernel

private def box27686_30_gram3207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3207_run0.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372))).map Grid.toRows)
private def box27686_30_gram3207_run32 : Option (Grid 12) := box27686_30_gram3207_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3207_run32_eq : (box27686_30_gram3207_run0.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372)) = box27686_30_gram3207_run32 := by decide +kernel

private def box27686_30_gram3207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3207_run32.bind (run row27686Orientation.signs 2 0x108381a2))).map Grid.toRows)
private def box27686_30_gram3207_run64 : Option (Grid 12) := box27686_30_gram3207_run64Rows.map Grid.ofRows
private theorem box27686_30_gram3207_run64_eq : (box27686_30_gram3207_run32.bind (run row27686Orientation.signs 2 0x108381a2)) = box27686_30_gram3207_run64 := by decide +kernel

private theorem box27686_30_gram3207_run : box27686_30_gram3206_left.bind (run row27686Orientation.signs 66 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372a2714351a051405195415031762182a02130321076539143615254715371a2715271a0515431523182302130632032a78073507375a1a471a371437175317031) = box27686_30_gram3207_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372a2714351a051405195415031762182a02130321076539143615254715371a2715271a0515431523182302130632032a78073507375a1a471a371437175317031 box27686_30_gram3207_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372 box27686_30_gram3207_run32_eq (box27686_30_gram3207_run64_eq))

def box27686_30_gram3207 : Tree 12 := .close 66 0x108381a280a2826186b996b898b661a5a67196718621762198a082a086b998b661a58073a6719671a2718621762198a0a94021303210617587a382a3975391439043a372a2714351a051405195415031762182a02130321076539143615254715371a2715271a0515431523182302130632032a78073507375a1a471a371437175317031
private theorem box27686_30_gram3207_checked : box27686_30_gram3207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3206_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3207_run (by decide +kernel)

private def box27686_30_gram3208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3206_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_30_gram3208_run0 : Option (Grid 12) := box27686_30_gram3208_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3208_run0_eq : (box27686_30_gram3206_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_30_gram3208_run0 := by decide +kernel

private theorem box27686_30_gram3208_run : box27686_30_gram3206_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_30_gram3208_run0 :=
  box27686_30_gram3208_run0_eq

def box27686_30_gram3208 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_30_gram3208_checked : box27686_30_gram3208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3206_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3208_run (by decide +kernel)

def box27686_30_gram3206 : Tree 12 := .split 0 0x0 1 7 (-40633947157329) box27686_30_gram3207 box27686_30_gram3208
private theorem box27686_30_gram3206_checked : box27686_30_gram3206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3205_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3206_run box27686_30_gram3206_left_eq box27686_30_gram3206_right_eq box27686_30_gram3207_checked box27686_30_gram3208_checked

private def box27686_30_gram3209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3205_right.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_30_gram3209_run0 : Option (Grid 12) := box27686_30_gram3209_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3209_run0_eq : (box27686_30_gram3205_right.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_30_gram3209_run0 := by decide +kernel

private theorem box27686_30_gram3209_run : box27686_30_gram3205_right.bind (run row27686Orientation.signs 12 0x321032a721a7a271a3212130321021a7a271213032a7a371) = box27686_30_gram3209_run0 :=
  box27686_30_gram3209_run0_eq

def box27686_30_gram3209 : Tree 12 := .close 12 0x321032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_30_gram3209_checked : box27686_30_gram3209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3205_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3209_run (by decide +kernel)

def box27686_30_gram3205 : Tree 12 := .split 6 0x321021303210213032a7a371 1 10 (130922616308685) box27686_30_gram3206 box27686_30_gram3209
private theorem box27686_30_gram3205_checked : box27686_30_gram3205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3204_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3205_run box27686_30_gram3205_left_eq box27686_30_gram3205_right_eq box27686_30_gram3206_checked box27686_30_gram3209_checked

private def box27686_30_gram3210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3204_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219830823032a761a582a3827380739143a3727032a271a621a3212130321043a732a7617587a3a3727621a3212130321076a26152a27152715231213032a7a371))).map Grid.toRows)
private def box27686_30_gram3210_run0 : Option (Grid 12) := box27686_30_gram3210_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3210_run0_eq : (box27686_30_gram3204_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219830823032a761a582a3827380739143a3727032a271a621a3212130321043a732a7617587a3a3727621a3212130321076a26152a27152715231213032a7a371)) = box27686_30_gram3210_run0 := by decide +kernel

private def box27686_30_gram3210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3210_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69671973186217621))).map Grid.toRows)
private def box27686_30_gram3210_run32 : Option (Grid 12) := box27686_30_gram3210_run32Rows.map Grid.ofRows
private theorem box27686_30_gram3210_run32_eq : (box27686_30_gram3210_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69671973186217621)) = box27686_30_gram3210_run32 := by decide +kernel

private theorem box27686_30_gram3210_run : box27686_30_gram3204_right.bind (run row27686Orientation.signs 39 0x86b996b898b696719731862176219830823032a761a582a3827380739143a3727032a271a621a3212130321043a732a7617587a3a3727621a3212130321076a26152a27152715231213032a7a371) = box27686_30_gram3210_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696719731862176219830823032a761a582a3827380739143a3727032a271a621a3212130321043a732a7617587a3a3727621a3212130321076a26152a27152715231213032a7a371 box27686_30_gram3210_run0_eq (box27686_30_gram3210_run32_eq)

def box27686_30_gram3210 : Tree 12 := .close 39 0x86b996b898b696719731862176219830823032a761a582a3827380739143a3727032a271a621a3212130321043a732a7617587a3a3727621a3212130321076a26152a27152715231213032a7a371
private theorem box27686_30_gram3210_checked : box27686_30_gram3210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3204_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3210_run (by decide +kernel)

def box27686_30_gram3204 : Tree 12 := .split 5 0x3210213032a775a1a371 3 7 (127392946700546) box27686_30_gram3205 box27686_30_gram3210
private theorem box27686_30_gram3204_checked : box27686_30_gram3204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3202_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3204_run box27686_30_gram3204_left_eq box27686_30_gram3204_right_eq box27686_30_gram3205_checked box27686_30_gram3210_checked

def box27686_30_gram3202 : Tree 12 := .split 0 0x0 1 7 (-51391522361056) box27686_30_gram3203 box27686_30_gram3204
private theorem box27686_30_gram3202_checked : box27686_30_gram3202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3201_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3202_run box27686_30_gram3202_left_eq box27686_30_gram3202_right_eq box27686_30_gram3203_checked box27686_30_gram3204_checked

private def box27686_30_gram3211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3201_right.bind (run row27686Orientation.signs 27 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a271a35153412130321043a732a7a3515341213032a754a1a351))).map Grid.toRows)
private def box27686_30_gram3211_run0 : Option (Grid 12) := box27686_30_gram3211_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3211_run0_eq : (box27686_30_gram3201_right.bind (run row27686Orientation.signs 27 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a271a35153412130321043a732a7a3515341213032a754a1a351)) = box27686_30_gram3211_run0 := by decide +kernel

private theorem box27686_30_gram3211_run : box27686_30_gram3201_right.bind (run row27686Orientation.signs 27 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a271a35153412130321043a732a7a3515341213032a754a1a351) = box27686_30_gram3211_run0 :=
  box27686_30_gram3211_run0_eq

def box27686_30_gram3211 : Tree 12 := .close 27 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a271a35153412130321043a732a7a3515341213032a754a1a351
private theorem box27686_30_gram3211_checked : box27686_30_gram3211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3201_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3211_run (by decide +kernel)

def box27686_30_gram3201 : Tree 12 := .split 2 0x43a7a273 1 10 (142149976792583) box27686_30_gram3202 box27686_30_gram3211
private theorem box27686_30_gram3201_checked : box27686_30_gram3201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3200_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3201_run box27686_30_gram3201_left_eq box27686_30_gram3201_right_eq box27686_30_gram3202_checked box27686_30_gram3211_checked

private def box27686_30_gram3212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3200_right.bind (run row27686Orientation.signs 4 0x703171a570937531))).map Grid.toRows)
private def box27686_30_gram3212_run0 : Option (Grid 12) := box27686_30_gram3212_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3212_run0_eq : (box27686_30_gram3200_right.bind (run row27686Orientation.signs 4 0x703171a570937531)) = box27686_30_gram3212_run0 := by decide +kernel

private theorem box27686_30_gram3212_run : box27686_30_gram3200_right.bind (run row27686Orientation.signs 4 0x703171a570937531) = box27686_30_gram3212_run0 :=
  box27686_30_gram3212_run0_eq

def box27686_30_gram3212 : Tree 12 := .close 4 0x703171a570937531
private theorem box27686_30_gram3212_checked : box27686_30_gram3212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3200_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3212_run (by decide +kernel)

def box27686_30_gram3200 : Tree 12 := .split 0 0x0 3 7 (139124545699893) box27686_30_gram3201 box27686_30_gram3212
private theorem box27686_30_gram3200_checked : box27686_30_gram3200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3198_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3200_run box27686_30_gram3200_left_eq box27686_30_gram3200_right_eq box27686_30_gram3201_checked box27686_30_gram3212_checked

def box27686_30_gram3198 : Tree 12 := .split 0 0x0 1 7 (-72906672768509) box27686_30_gram3199 box27686_30_gram3200
private theorem box27686_30_gram3198_checked : box27686_30_gram3198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3197_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3198_run box27686_30_gram3198_left_eq box27686_30_gram3198_right_eq box27686_30_gram3199_checked box27686_30_gram3200_checked

private def box27686_30_gram3213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3197_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_30_gram3213_run0 : Option (Grid 12) := box27686_30_gram3213_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3213_run0_eq : (box27686_30_gram3197_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_30_gram3213_run0 := by decide +kernel

private theorem box27686_30_gram3213_run : box27686_30_gram3197_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_30_gram3213_run0 :=
  box27686_30_gram3213_run0_eq

def box27686_30_gram3213 : Tree 12 := .close 1 0xa531
private theorem box27686_30_gram3213_checked : box27686_30_gram3213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3197_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3213_run (by decide +kernel)

def box27686_30_gram3197 : Tree 12 := .split 0 0x0 1 10 (164604697760379) box27686_30_gram3198 box27686_30_gram3213
private theorem box27686_30_gram3197_checked : box27686_30_gram3197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3196_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3197_run box27686_30_gram3197_left_eq box27686_30_gram3197_right_eq box27686_30_gram3198_checked box27686_30_gram3213_checked

private def box27686_30_gram3214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram3196_right.bind (run row27686Orientation.signs 2 0x97317130))).map Grid.toRows)
private def box27686_30_gram3214_run0 : Option (Grid 12) := box27686_30_gram3214_run0Rows.map Grid.ofRows
private theorem box27686_30_gram3214_run0_eq : (box27686_30_gram3196_right.bind (run row27686Orientation.signs 2 0x97317130)) = box27686_30_gram3214_run0 := by decide +kernel

private theorem box27686_30_gram3214_run : box27686_30_gram3196_right.bind (run row27686Orientation.signs 2 0x97317130) = box27686_30_gram3214_run0 :=
  box27686_30_gram3214_run0_eq

def box27686_30_gram3214 : Tree 12 := .close 2 0x97317130
private theorem box27686_30_gram3214_checked : box27686_30_gram3214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3196_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram3214_run (by decide +kernel)

def box27686_30_gram3196 : Tree 12 := .split 1 0xa351 3 7 (162587743698586) box27686_30_gram3197 box27686_30_gram3214
theorem box27686_30_gram3196_checked : box27686_30_gram3196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram3140_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram3196_run box27686_30_gram3196_left_eq box27686_30_gram3196_right_eq box27686_30_gram3197_checked box27686_30_gram3214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
