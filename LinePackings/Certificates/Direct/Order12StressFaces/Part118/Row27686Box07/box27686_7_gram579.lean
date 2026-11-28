module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram573_right.bind (run row27686Orientation.signs 7 0x3210213032102173213032707031))).map Grid.toRows)
private def box27686_7_gram579_run0 : Option (Grid 12) := box27686_7_gram579_run0Rows.map Grid.ofRows
private theorem box27686_7_gram579_run0_eq : (box27686_7_gram573_right.bind (run row27686Orientation.signs 7 0x3210213032102173213032707031)) = box27686_7_gram579_run0 := by decide +kernel

private theorem box27686_7_gram579_run : box27686_7_gram573_right.bind (run row27686Orientation.signs 7 0x3210213032102173213032707031) = box27686_7_gram579_run0 :=
  box27686_7_gram579_run0_eq

private def box27686_7_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram579_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram579_left : Option (Grid 12) := box27686_7_gram579_leftRows.map Grid.ofRows
private theorem box27686_7_gram579_left_eq : splitChild? row27686Orientation.signs box27686_7_gram579_run0 0 0 1 10 (87828585099816) false = box27686_7_gram579_left := by decide +kernel

private def box27686_7_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram579_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram579_right : Option (Grid 12) := box27686_7_gram579_rightRows.map Grid.ofRows
private theorem box27686_7_gram579_right_eq : splitChild? row27686Orientation.signs box27686_7_gram579_run0 0 0 1 10 (87828585099816) true = box27686_7_gram579_right := by decide +kernel

private def box27686_7_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram579_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram580_run0 : Option (Grid 12) := box27686_7_gram580_run0Rows.map Grid.ofRows
private theorem box27686_7_gram580_run0_eq : (box27686_7_gram579_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram580_run0 := by decide +kernel

private theorem box27686_7_gram580_run : box27686_7_gram579_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram580_run0 :=
  box27686_7_gram580_run0_eq

private def box27686_7_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram580_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram580_left : Option (Grid 12) := box27686_7_gram580_leftRows.map Grid.ofRows
private theorem box27686_7_gram580_left_eq : splitChild? row27686Orientation.signs box27686_7_gram580_run0 0 0 3 7 (72573870776630) false = box27686_7_gram580_left := by decide +kernel

private def box27686_7_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram580_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram580_right : Option (Grid 12) := box27686_7_gram580_rightRows.map Grid.ofRows
private theorem box27686_7_gram580_right_eq : splitChild? row27686Orientation.signs box27686_7_gram580_run0 0 0 3 7 (72573870776630) true = box27686_7_gram580_right := by decide +kernel

private def box27686_7_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram580_left.bind (run row27686Orientation.signs 11 0x9830321081738073703287a121303210817387a12173))).map Grid.toRows)
private def box27686_7_gram581_run0 : Option (Grid 12) := box27686_7_gram581_run0Rows.map Grid.ofRows
private theorem box27686_7_gram581_run0_eq : (box27686_7_gram580_left.bind (run row27686Orientation.signs 11 0x9830321081738073703287a121303210817387a12173)) = box27686_7_gram581_run0 := by decide +kernel

private theorem box27686_7_gram581_run : box27686_7_gram580_left.bind (run row27686Orientation.signs 11 0x9830321081738073703287a121303210817387a12173) = box27686_7_gram581_run0 :=
  box27686_7_gram581_run0_eq

private def box27686_7_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram581_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram581_left : Option (Grid 12) := box27686_7_gram581_leftRows.map Grid.ofRows
private theorem box27686_7_gram581_left_eq : splitChild? row27686Orientation.signs box27686_7_gram581_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram581_left := by decide +kernel

private def box27686_7_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram581_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram581_right : Option (Grid 12) := box27686_7_gram581_rightRows.map Grid.ofRows
private theorem box27686_7_gram581_right_eq : splitChild? row27686Orientation.signs box27686_7_gram581_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram581_right := by decide +kernel

private def box27686_7_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram581_left.bind (run row27686Orientation.signs 32 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a1987195718571954197319031862186a561a591748193a983978385735273a65376536352987153719731918063209174978382735273a0738073607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_7_gram582_run0 : Option (Grid 12) := box27686_7_gram582_run0Rows.map Grid.ofRows
private theorem box27686_7_gram582_run0_eq : (box27686_7_gram581_left.bind (run row27686Orientation.signs 32 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a1987195718571954197319031862186a561a591748193a983978385735273a65376536352987153719731918063209174978382735273a0738073607287a175a1a471a37153717031)) = box27686_7_gram582_run0 := by decide +kernel

private def box27686_7_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram582_run0.bind (run row27686Orientation.signs 25 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a19871957185719541))).map Grid.toRows)
private def box27686_7_gram582_run32 : Option (Grid 12) := box27686_7_gram582_run32Rows.map Grid.ofRows
private theorem box27686_7_gram582_run32_eq : (box27686_7_gram582_run0.bind (run row27686Orientation.signs 25 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a19871957185719541)) = box27686_7_gram582_run32 := by decide +kernel

private theorem box27686_7_gram582_run : box27686_7_gram581_left.bind (run row27686Orientation.signs 57 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a1987195718571954197319031862186a561a591748193a983978385735273a65376536352987153719731918063209174978382735273a0738073607287a175a1a471a37153717031) = box27686_7_gram582_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a1987195718571954197319031862186a561a591748193a983978385735273a65376536352987153719731918063209174978382735273a0738073607287a175a1a471a37153717031 box27686_7_gram582_run0_eq (box27686_7_gram582_run32_eq)

def box27686_7_gram582 : Tree 12 := .close 57 0x9680861086b961a960a996b896a561a5a685a9749174819397839573857391738073a6536072635287a1987195718571954197319031862186a561a591748193a983978385735273a65376536352987153719731918063209174978382735273a0738073607287a175a1a471a37153717031
private theorem box27686_7_gram582_checked : box27686_7_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram581_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram582_run (by decide +kernel)

private def box27686_7_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram581_right.bind (run row27686Orientation.signs 27 0x817661758173763287a1321063a886a5a6858573a65386537653635285715371213063203210527381732173607287a175a1a3715371))).map Grid.toRows)
private def box27686_7_gram583_run0 : Option (Grid 12) := box27686_7_gram583_run0Rows.map Grid.ofRows
private theorem box27686_7_gram583_run0_eq : (box27686_7_gram581_right.bind (run row27686Orientation.signs 27 0x817661758173763287a1321063a886a5a6858573a65386537653635285715371213063203210527381732173607287a175a1a3715371)) = box27686_7_gram583_run0 := by decide +kernel

private theorem box27686_7_gram583_run : box27686_7_gram581_right.bind (run row27686Orientation.signs 27 0x817661758173763287a1321063a886a5a6858573a65386537653635285715371213063203210527381732173607287a175a1a3715371) = box27686_7_gram583_run0 :=
  box27686_7_gram583_run0_eq

def box27686_7_gram583 : Tree 12 := .close 27 0x817661758173763287a1321063a886a5a6858573a65386537653635285715371213063203210527381732173607287a175a1a3715371
private theorem box27686_7_gram583_checked : box27686_7_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram581_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram583_run (by decide +kernel)

def box27686_7_gram581 : Tree 12 := .split 11 0x9830321081738073703287a121303210817387a12173 1 7 (-29110064266603) box27686_7_gram582 box27686_7_gram583
private theorem box27686_7_gram581_checked : box27686_7_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram580_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram581_run box27686_7_gram581_left_eq box27686_7_gram581_right_eq box27686_7_gram582_checked box27686_7_gram583_checked

private theorem box27686_7_gram584_run : box27686_7_gram580_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram580_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram580_right

private def box27686_7_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram580_right 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram584_left : Option (Grid 12) := box27686_7_gram584_leftRows.map Grid.ofRows
private theorem box27686_7_gram584_left_eq : splitChild? row27686Orientation.signs box27686_7_gram580_right 0 0 1 7 (-29110064266603) false = box27686_7_gram584_left := by decide +kernel

private def box27686_7_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram580_right 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram584_right : Option (Grid 12) := box27686_7_gram584_rightRows.map Grid.ofRows
private theorem box27686_7_gram584_right_eq : splitChild? row27686Orientation.signs box27686_7_gram580_right 0 0 1 7 (-29110064266603) true = box27686_7_gram584_right := by decide +kernel

private def box27686_7_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram584_left.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193978391738173807387a184718741903140319174849381939783a2739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031))).map Grid.toRows)
private def box27686_7_gram585_run0 : Option (Grid 12) := box27686_7_gram585_run0Rows.map Grid.ofRows
private theorem box27686_7_gram585_run0_eq : (box27686_7_gram584_left.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193978391738173807387a184718741903140319174849381939783a2739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031)) = box27686_7_gram585_run0 := by decide +kernel

private def box27686_7_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram585_run0.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193))).map Grid.toRows)
private def box27686_7_gram585_run32 : Option (Grid 12) := box27686_7_gram585_run32Rows.map Grid.ofRows
private theorem box27686_7_gram585_run32_eq : (box27686_7_gram585_run0.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193)) = box27686_7_gram585_run32 := by decide +kernel

private def box27686_7_gram585_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram585_run32.bind (run row27686Orientation.signs 2 0xb0848073))).map Grid.toRows)
private def box27686_7_gram585_run64 : Option (Grid 12) := box27686_7_gram585_run64Rows.map Grid.ofRows
private theorem box27686_7_gram585_run64_eq : (box27686_7_gram585_run32.bind (run row27686Orientation.signs 2 0xb0848073)) = box27686_7_gram585_run64 := by decide +kernel

private theorem box27686_7_gram585_run : box27686_7_gram584_left.bind (run row27686Orientation.signs 66 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193978391738173807387a184718741903140319174849381939783a2739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031) = box27686_7_gram585_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193978391738173807387a184718741903140319174849381939783a2739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031 box27686_7_gram585_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193 box27686_7_gram585_run32_eq (box27686_7_gram585_run64_eq))

def box27686_7_gram585 : Tree 12 := .close 66 0xb0848073b07287a1b2a1ba81b781b48140818471873170318490b198b197719491748193978391838173807387a1b78187419731903184909840b794b194b18491748193978391738173807387a184718741903140319174849381939783a2739843914384a1437184a084903270983043a784a5a073807387a18571a4715471a3717031
private theorem box27686_7_gram585_checked : box27686_7_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram585_run (by decide +kernel)

private def box27686_7_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram584_right.bind (run row27686Orientation.signs 32 0x862161a5a65363523210827352732130321086a5a653635221306320321052738173607287a1213032108173765387a18571537121306320321081732173607287a175a1a37176517031))).map Grid.toRows)
private def box27686_7_gram586_run0 : Option (Grid 12) := box27686_7_gram586_run0Rows.map Grid.ofRows
private theorem box27686_7_gram586_run0_eq : (box27686_7_gram584_right.bind (run row27686Orientation.signs 32 0x862161a5a65363523210827352732130321086a5a653635221306320321052738173607287a1213032108173765387a18571537121306320321081732173607287a175a1a37176517031)) = box27686_7_gram586_run0 := by decide +kernel

private def box27686_7_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram586_run0.bind (run row27686Orientation.signs 5 0x862161a5a65363523210))).map Grid.toRows)
private def box27686_7_gram586_run32 : Option (Grid 12) := box27686_7_gram586_run32Rows.map Grid.ofRows
private theorem box27686_7_gram586_run32_eq : (box27686_7_gram586_run0.bind (run row27686Orientation.signs 5 0x862161a5a65363523210)) = box27686_7_gram586_run32 := by decide +kernel

private theorem box27686_7_gram586_run : box27686_7_gram584_right.bind (run row27686Orientation.signs 37 0x862161a5a65363523210827352732130321086a5a653635221306320321052738173607287a1213032108173765387a18571537121306320321081732173607287a175a1a37176517031) = box27686_7_gram586_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862161a5a65363523210827352732130321086a5a653635221306320321052738173607287a1213032108173765387a18571537121306320321081732173607287a175a1a37176517031 box27686_7_gram586_run0_eq (box27686_7_gram586_run32_eq)

private def box27686_7_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram586_run32 0 0 1 10 (76084880933173) false).map Grid.toRows)
private def box27686_7_gram586_left : Option (Grid 12) := box27686_7_gram586_leftRows.map Grid.ofRows
private theorem box27686_7_gram586_left_eq : splitChild? row27686Orientation.signs box27686_7_gram586_run32 0 0 1 10 (76084880933173) false = box27686_7_gram586_left := by decide +kernel

private def box27686_7_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram586_run32 0 0 1 10 (76084880933173) true).map Grid.toRows)
private def box27686_7_gram586_right : Option (Grid 12) := box27686_7_gram586_rightRows.map Grid.ofRows
private theorem box27686_7_gram586_right_eq : splitChild? row27686Orientation.signs box27686_7_gram586_run32 0 0 1 10 (76084880933173) true = box27686_7_gram586_right := by decide +kernel

private def box27686_7_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram586_left.bind (run row27686Orientation.signs 19 0x85768675856276328671762163a861a5a6858265857382735273a653765387a185a175a1a371))).map Grid.toRows)
private def box27686_7_gram587_run0 : Option (Grid 12) := box27686_7_gram587_run0Rows.map Grid.ofRows
private theorem box27686_7_gram587_run0_eq : (box27686_7_gram586_left.bind (run row27686Orientation.signs 19 0x85768675856276328671762163a861a5a6858265857382735273a653765387a185a175a1a371)) = box27686_7_gram587_run0 := by decide +kernel

private theorem box27686_7_gram587_run : box27686_7_gram586_left.bind (run row27686Orientation.signs 19 0x85768675856276328671762163a861a5a6858265857382735273a653765387a185a175a1a371) = box27686_7_gram587_run0 :=
  box27686_7_gram587_run0_eq

def box27686_7_gram587 : Tree 12 := .close 19 0x85768675856276328671762163a861a5a6858265857382735273a653765387a185a175a1a371
private theorem box27686_7_gram587_checked : box27686_7_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram587_run (by decide +kernel)

private def box27686_7_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram586_right.bind (run row27686Orientation.signs 32 0xa521213032105286218661a5a68586756175826585738273527381738562763287a1867185715371762163a861a5a68582658573827352738173a653765387a175a1a371))).map Grid.toRows)
private def box27686_7_gram588_run0 : Option (Grid 12) := box27686_7_gram588_run0Rows.map Grid.ofRows
private theorem box27686_7_gram588_run0_eq : (box27686_7_gram586_right.bind (run row27686Orientation.signs 32 0xa521213032105286218661a5a68586756175826585738273527381738562763287a1867185715371762163a861a5a68582658573827352738173a653765387a175a1a371)) = box27686_7_gram588_run0 := by decide +kernel

private def box27686_7_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram588_run0.bind (run row27686Orientation.signs 2 0xa5212130))).map Grid.toRows)
private def box27686_7_gram588_run32 : Option (Grid 12) := box27686_7_gram588_run32Rows.map Grid.ofRows
private theorem box27686_7_gram588_run32_eq : (box27686_7_gram588_run0.bind (run row27686Orientation.signs 2 0xa5212130)) = box27686_7_gram588_run32 := by decide +kernel

private theorem box27686_7_gram588_run : box27686_7_gram586_right.bind (run row27686Orientation.signs 34 0xa521213032105286218661a5a68586756175826585738273527381738562763287a1867185715371762163a861a5a68582658573827352738173a653765387a175a1a371) = box27686_7_gram588_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa521213032105286218661a5a68586756175826585738273527381738562763287a1867185715371762163a861a5a68582658573827352738173a653765387a175a1a371 box27686_7_gram588_run0_eq (box27686_7_gram588_run32_eq)

def box27686_7_gram588 : Tree 12 := .close 34 0xa521213032105286218661a5a68586756175826585738273527381738562763287a1867185715371762163a861a5a68582658573827352738173a653765387a175a1a371
private theorem box27686_7_gram588_checked : box27686_7_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram588_run (by decide +kernel)

def box27686_7_gram586 : Tree 12 := .split 37 0x862161a5a65363523210827352732130321086a5a653635221306320321052738173607287a1213032108173765387a18571537121306320321081732173607287a175a1a37176517031 1 10 (76084880933173) box27686_7_gram587 box27686_7_gram588
private theorem box27686_7_gram586_checked : box27686_7_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram586_run box27686_7_gram586_left_eq box27686_7_gram586_right_eq box27686_7_gram587_checked box27686_7_gram588_checked

def box27686_7_gram584 : Tree 12 := .split 0 0x0 1 7 (-29110064266603) box27686_7_gram585 box27686_7_gram586
private theorem box27686_7_gram584_checked : box27686_7_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram580_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram584_run box27686_7_gram584_left_eq box27686_7_gram584_right_eq box27686_7_gram585_checked box27686_7_gram586_checked

def box27686_7_gram580 : Tree 12 := .split 1 0x75a1 3 7 (72573870776630) box27686_7_gram581 box27686_7_gram584
private theorem box27686_7_gram580_checked : box27686_7_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram580_run box27686_7_gram580_left_eq box27686_7_gram580_right_eq box27686_7_gram581_checked box27686_7_gram584_checked

private def box27686_7_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram579_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_7_gram589_run0 : Option (Grid 12) := box27686_7_gram589_run0Rows.map Grid.ofRows
private theorem box27686_7_gram589_run0_eq : (box27686_7_gram579_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_7_gram589_run0 := by decide +kernel

private theorem box27686_7_gram589_run : box27686_7_gram579_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_7_gram589_run0 :=
  box27686_7_gram589_run0_eq

private def box27686_7_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram589_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram589_left : Option (Grid 12) := box27686_7_gram589_leftRows.map Grid.ofRows
private theorem box27686_7_gram589_left_eq : splitChild? row27686Orientation.signs box27686_7_gram589_run0 0 0 3 7 (72573870776630) false = box27686_7_gram589_left := by decide +kernel

private def box27686_7_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram589_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram589_right : Option (Grid 12) := box27686_7_gram589_rightRows.map Grid.ofRows
private theorem box27686_7_gram589_right_eq : splitChild? row27686Orientation.signs box27686_7_gram589_run0 0 0 3 7 (72573870776630) true = box27686_7_gram589_right := by decide +kernel

private def box27686_7_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram589_left.bind (run row27686Orientation.signs 21 0x8173807387a132108173703287a121303210817387a121303210817387a121303210817387a184712173))).map Grid.toRows)
private def box27686_7_gram590_run0 : Option (Grid 12) := box27686_7_gram590_run0Rows.map Grid.ofRows
private theorem box27686_7_gram590_run0_eq : (box27686_7_gram589_left.bind (run row27686Orientation.signs 21 0x8173807387a132108173703287a121303210817387a121303210817387a121303210817387a184712173)) = box27686_7_gram590_run0 := by decide +kernel

private theorem box27686_7_gram590_run : box27686_7_gram589_left.bind (run row27686Orientation.signs 21 0x8173807387a132108173703287a121303210817387a121303210817387a121303210817387a184712173) = box27686_7_gram590_run0 :=
  box27686_7_gram590_run0_eq

private def box27686_7_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram590_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram590_left : Option (Grid 12) := box27686_7_gram590_leftRows.map Grid.ofRows
private theorem box27686_7_gram590_left_eq : splitChild? row27686Orientation.signs box27686_7_gram590_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram590_left := by decide +kernel

private def box27686_7_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram590_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram590_right : Option (Grid 12) := box27686_7_gram590_rightRows.map Grid.ofRows
private theorem box27686_7_gram590_right_eq : splitChild? row27686Orientation.signs box27686_7_gram590_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram590_right := by decide +kernel

private def box27686_7_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram590_left.bind (run row27686Orientation.signs 32 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a621984061a5917484939783527381738073a653635287a184a15371437140319840632084a743a7a273527381738073607287a175a1a471a37153714371703184909830))).map Grid.toRows)
private def box27686_7_gram591_run0 : Option (Grid 12) := box27686_7_gram591_run0Rows.map Grid.ofRows
private theorem box27686_7_gram591_run0_eq : (box27686_7_gram590_left.bind (run row27686Orientation.signs 32 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a621984061a5917484939783527381738073a653635287a184a15371437140319840632084a743a7a273527381738073607287a175a1a471a37153714371703184909830)) = box27686_7_gram591_run0 := by decide +kernel

private def box27686_7_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram591_run0.bind (run row27686Orientation.signs 32 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a6219840))).map Grid.toRows)
private def box27686_7_gram591_run32 : Option (Grid 12) := box27686_7_gram591_run32Rows.map Grid.ofRows
private theorem box27686_7_gram591_run32_eq : (box27686_7_gram591_run0.bind (run row27686Orientation.signs 32 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a6219840)) = box27686_7_gram591_run32 := by decide +kernel

private def box27686_7_gram591_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram591_run32.bind (run row27686Orientation.signs 4 0x7196617591749783))).map Grid.toRows)
private def box27686_7_gram591_run64 : Option (Grid 12) := box27686_7_gram591_run64Rows.map Grid.ofRows
private theorem box27686_7_gram591_run64_eq : (box27686_7_gram591_run32.bind (run row27686Orientation.signs 4 0x7196617591749783)) = box27686_7_gram591_run64 := by decide +kernel

private theorem box27686_7_gram591_run : box27686_7_gram590_left.bind (run row27686Orientation.signs 68 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a621984061a5917484939783527381738073a653635287a184a15371437140319840632084a743a7a273527381738073607287a175a1a471a37153714371703184909830) = box27686_7_gram591_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a621984061a5917484939783527381738073a653635287a184a15371437140319840632084a743a7a273527381738073607287a175a1a471a37153714371703184909830 box27686_7_gram591_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a6219840 box27686_7_gram591_run32_eq (box27686_7_gram591_run64_eq))

def box27686_7_gram591 : Tree 12 := .close 68 0x719661759174978387a1768196719731762186b996b861a5917481939783917387a196719731a6218621984061a59174819397838273917380737653635287a184a14031a621984061a5917484939783527381738073a653635287a184a15371437140319840632084a743a7a273527381738073607287a175a1a471a37153714371703184909830
private theorem box27686_7_gram591_checked : box27686_7_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram591_run (by decide +kernel)

private def box27686_7_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram590_right.bind (run row27686Orientation.signs 28 0x81628261618761758273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371))).map Grid.toRows)
private def box27686_7_gram592_run0 : Option (Grid 12) := box27686_7_gram592_run0Rows.map Grid.ofRows
private theorem box27686_7_gram592_run0_eq : (box27686_7_gram590_right.bind (run row27686Orientation.signs 28 0x81628261618761758273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371)) = box27686_7_gram592_run0 := by decide +kernel

private theorem box27686_7_gram592_run : box27686_7_gram590_right.bind (run row27686Orientation.signs 28 0x81628261618761758273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371) = box27686_7_gram592_run0 :=
  box27686_7_gram592_run0_eq

def box27686_7_gram592 : Tree 12 := .close 28 0x81628261618761758273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a371
private theorem box27686_7_gram592_checked : box27686_7_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram592_run (by decide +kernel)

def box27686_7_gram590 : Tree 12 := .split 21 0x8173807387a132108173703287a121303210817387a121303210817387a121303210817387a184712173 1 7 (-29110064266603) box27686_7_gram591 box27686_7_gram592
private theorem box27686_7_gram590_checked : box27686_7_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram590_run box27686_7_gram590_left_eq box27686_7_gram590_right_eq box27686_7_gram591_checked box27686_7_gram592_checked

private def box27686_7_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram589_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_7_gram593_run0 : Option (Grid 12) := box27686_7_gram593_run0Rows.map Grid.ofRows
private theorem box27686_7_gram593_run0_eq : (box27686_7_gram589_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_7_gram593_run0 := by decide +kernel

private theorem box27686_7_gram593_run : box27686_7_gram589_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_7_gram593_run0 :=
  box27686_7_gram593_run0_eq

private def box27686_7_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram593_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram593_left : Option (Grid 12) := box27686_7_gram593_leftRows.map Grid.ofRows
private theorem box27686_7_gram593_left_eq : splitChild? row27686Orientation.signs box27686_7_gram593_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram593_left := by decide +kernel

private def box27686_7_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram593_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram593_right : Option (Grid 12) := box27686_7_gram593_rightRows.map Grid.ofRows
private theorem box27686_7_gram593_right_eq : splitChild? row27686Orientation.signs box27686_7_gram593_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram593_right := by decide +kernel

private def box27686_7_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram593_left.bind (run row27686Orientation.signs 32 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1984084938193a983403184a098408473a27321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram594_run0 : Option (Grid 12) := box27686_7_gram594_run0Rows.map Grid.ofRows
private theorem box27686_7_gram594_run0_eq : (box27686_7_gram593_left.bind (run row27686Orientation.signs 32 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1984084938193a983403184a098408473a27321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031)) = box27686_7_gram594_run0 := by decide +kernel

private def box27686_7_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram594_run0.bind (run row27686Orientation.signs 32 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1))).map Grid.toRows)
private def box27686_7_gram594_run32 : Option (Grid 12) := box27686_7_gram594_run32Rows.map Grid.ofRows
private theorem box27686_7_gram594_run32_eq : (box27686_7_gram594_run0.bind (run row27686Orientation.signs 32 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1)) = box27686_7_gram594_run32 := by decide +kernel

private def box27686_7_gram594_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram594_run32.bind (run row27686Orientation.signs 32 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a19031))).map Grid.toRows)
private def box27686_7_gram594_run64 : Option (Grid 12) := box27686_7_gram594_run64Rows.map Grid.ofRows
private theorem box27686_7_gram594_run64_eq : (box27686_7_gram594_run32.bind (run row27686Orientation.signs 32 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a19031)) = box27686_7_gram594_run64 := by decide +kernel

private def box27686_7_gram594_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram594_run64.bind (run row27686Orientation.signs 24 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a97491748193978391738073))).map Grid.toRows)
private def box27686_7_gram594_run96 : Option (Grid 12) := box27686_7_gram594_run96Rows.map Grid.ofRows
private theorem box27686_7_gram594_run96_eq : (box27686_7_gram594_run64.bind (run row27686Orientation.signs 24 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a97491748193978391738073)) = box27686_7_gram594_run96 := by decide +kernel

private theorem box27686_7_gram594_run : box27686_7_gram593_left.bind (run row27686Orientation.signs 120 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1984084938193a983403184a098408473a27321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031) = box27686_7_gram594_run96 :=
  run_from_eq row27686Orientation.signs 32 88 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1984084938193a983403184a098408473a27321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031 box27686_7_gram594_run0_eq (run_from_eq row27686Orientation.signs 32 56 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1 box27686_7_gram594_run32_eq (run_from_eq row27686Orientation.signs 32 24 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a19031 box27686_7_gram594_run64_eq (box27686_7_gram594_run96_eq)))

private def box27686_7_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram594_run96 0 0 1 10 (99572289266459) false).map Grid.toRows)
private def box27686_7_gram594_left : Option (Grid 12) := box27686_7_gram594_leftRows.map Grid.ofRows
private theorem box27686_7_gram594_left_eq : splitChild? row27686Orientation.signs box27686_7_gram594_run96 0 0 1 10 (99572289266459) false = box27686_7_gram594_left := by decide +kernel

private def box27686_7_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram594_run96 0 0 1 10 (99572289266459) true).map Grid.toRows)
private def box27686_7_gram594_right : Option (Grid 12) := box27686_7_gram594_rightRows.map Grid.ofRows
private theorem box27686_7_gram594_right_eq : splitChild? row27686Orientation.signs box27686_7_gram594_run96 0 0 1 10 (99572289266459) true = box27686_7_gram594_right := by decide +kernel

private def box27686_7_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram594_left.bind (run row27686Orientation.signs 32 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597b29752b6b785b265b18491748193a98397838573a273527391738173a0738073607287a185a175a184a154a1b78195718571a471a37195419731903192a08490))).map Grid.toRows)
private def box27686_7_gram595_run0 : Option (Grid 12) := box27686_7_gram595_run0Rows.map Grid.ofRows
private theorem box27686_7_gram595_run0_eq : (box27686_7_gram594_left.bind (run row27686Orientation.signs 32 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597b29752b6b785b265b18491748193a98397838573a273527391738173a0738073607287a185a175a184a154a1b78195718571a471a37195419731903192a08490)) = box27686_7_gram595_run0 := by decide +kernel

private def box27686_7_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram595_run0.bind (run row27686Orientation.signs 32 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597))).map Grid.toRows)
private def box27686_7_gram595_run32 : Option (Grid 12) := box27686_7_gram595_run32Rows.map Grid.ofRows
private theorem box27686_7_gram595_run32_eq : (box27686_7_gram595_run0.bind (run row27686Orientation.signs 32 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597)) = box27686_7_gram595_run32 := by decide +kernel

private theorem box27686_7_gram595_run : box27686_7_gram594_left.bind (run row27686Orientation.signs 64 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597b29752b6b785b265b18491748193a98397838573a273527391738173a0738073607287a185a175a184a154a1b78195718571a471a37195419731903192a08490) = box27686_7_gram595_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597b29752b6b785b265b18491748193a98397838573a273527391738173a0738073607287a185a175a184a154a1b78195718571a471a37195419731903192a08490 box27686_7_gram595_run0_eq (box27686_7_gram595_run32_eq)

def box27686_7_gram595 : Tree 12 := .close 64 0x21b8b198b29782b686a5b265b18491748193978385738273527391738173a653b562635287a1b78185718471537187415341973192a0849098406320b198b597b29752b6b785b265b18491748193a98397838573a273527391738173a0738073607287a185a175a184a154a1b78195718571a471a37195419731903192a08490
private theorem box27686_7_gram595_checked : box27686_7_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram594_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram595_run (by decide +kernel)

private def box27686_7_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram594_right.bind (run row27686Orientation.signs 32 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352857153719731903192a098406320b597b29752b6a97491748193a9839783a273827352739173a0738073607287a175a1b781a4718471a37195419731903192a0))).map Grid.toRows)
private def box27686_7_gram596_run0 : Option (Grid 12) := box27686_7_gram596_run0Rows.map Grid.ofRows
private theorem box27686_7_gram596_run0_eq : (box27686_7_gram594_right.bind (run row27686Orientation.signs 32 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352857153719731903192a098406320b597b29752b6a97491748193a9839783a273827352739173a0738073607287a175a1b781a4718471a37195419731903192a0)) = box27686_7_gram596_run0 := by decide +kernel

private def box27686_7_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram596_run0.bind (run row27686Orientation.signs 21 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352))).map Grid.toRows)
private def box27686_7_gram596_run32 : Option (Grid 12) := box27686_7_gram596_run32Rows.map Grid.ofRows
private theorem box27686_7_gram596_run32_eq : (box27686_7_gram596_run0.bind (run row27686Orientation.signs 21 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352)) = box27686_7_gram596_run32 := by decide +kernel

private theorem box27686_7_gram596_run : box27686_7_gram594_right.bind (run row27686Orientation.signs 53 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352857153719731903192a098406320b597b29752b6a97491748193a9839783a273827352739173a0738073607287a175a1b781a4718471a37195419731903192a0) = box27686_7_gram596_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352857153719731903192a098406320b597b29752b6a97491748193a9839783a273827352739173a0738073607287a175a1b781a4718471a37195419731903192a0 box27686_7_gram596_run0_eq (box27686_7_gram596_run32_eq)

def box27686_7_gram596 : Tree 12 := .close 53 0x7641762164906480218086b961a960a996b882b686a564a561a5a685b2655273a6538653765396726352857153719731903192a098406320b597b29752b6a97491748193a9839783a273827352739173a0738073607287a175a1b781a4718471a37195419731903192a0
private theorem box27686_7_gram596_checked : box27686_7_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram594_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram596_run (by decide +kernel)

def box27686_7_gram594 : Tree 12 := .split 120 0xb198b597b2979174819397839173807387a1b781957195419731903192a09840b198b184a9749174819397839173807387a1b4818471903184909840b198b197917481939783b1839173807387a1b78184719731903184909840b398b794b184917481939783b1839173807387a1903184909840b3989174819397839173807387a18471917481939783917387a191748193978387a184a198409174819397839173807387a184a191748193978387a1984084938193a983403184a098408473a27321738073914387a1547153714371403184903270984084a743a78173a0738073a07287a175a1a471a37143717031 1 10 (99572289266459) box27686_7_gram595 box27686_7_gram596
private theorem box27686_7_gram594_checked : box27686_7_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram593_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram594_run box27686_7_gram594_left_eq box27686_7_gram594_right_eq box27686_7_gram595_checked box27686_7_gram596_checked

private def box27686_7_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram593_right.bind (run row27686Orientation.signs 32 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5a273817380739753a6537653635287a19541213063203210527381739143607287a1537140312130321043a78173217387a175a1a4715471a371437176517031))).map Grid.toRows)
private def box27686_7_gram597_run0 : Option (Grid 12) := box27686_7_gram597_run0Rows.map Grid.ofRows
private theorem box27686_7_gram597_run0_eq : (box27686_7_gram593_right.bind (run row27686Orientation.signs 32 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5a273817380739753a6537653635287a19541213063203210527381739143607287a1537140312130321043a78173217387a175a1a4715471a371437176517031)) = box27686_7_gram597_run0 := by decide +kernel

private def box27686_7_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram597_run0.bind (run row27686Orientation.signs 29 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5))).map Grid.toRows)
private def box27686_7_gram597_run32 : Option (Grid 12) := box27686_7_gram597_run32Rows.map Grid.ofRows
private theorem box27686_7_gram597_run32_eq : (box27686_7_gram597_run0.bind (run row27686Orientation.signs 29 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5)) = box27686_7_gram597_run32 := by decide +kernel

private theorem box27686_7_gram597_run : box27686_7_gram593_right.bind (run row27686Orientation.signs 61 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5a273817380739753a6537653635287a19541213063203210527381739143607287a1537140312130321043a78173217387a175a1a4715471a371437176517031) = box27686_7_gram597_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5a273817380739753a6537653635287a19541213063203210527381739143607287a1537140312130321043a78173217387a175a1a4715471a371437176517031 box27686_7_gram597_run0_eq (box27686_7_gram597_run32_eq)

def box27686_7_gram597 : Tree 12 := .close 61 0x861086b996b898b661758073607276816081967186717621984096b884a76175978387a18671762198402130321084a761a5817387a1a62161a5a273817380739753a6537653635287a19541213063203210527381739143607287a1537140312130321043a78173217387a175a1a4715471a371437176517031
private theorem box27686_7_gram597_checked : box27686_7_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram593_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram597_run (by decide +kernel)

def box27686_7_gram593 : Tree 12 := .split 1 0x9230 1 7 (-29110064266603) box27686_7_gram594 box27686_7_gram597
private theorem box27686_7_gram593_checked : box27686_7_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram593_run box27686_7_gram593_left_eq box27686_7_gram593_right_eq box27686_7_gram594_checked box27686_7_gram597_checked

def box27686_7_gram589 : Tree 12 := .split 1 0x75a1 3 7 (72573870776630) box27686_7_gram590 box27686_7_gram593
private theorem box27686_7_gram589_checked : box27686_7_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram589_run box27686_7_gram589_left_eq box27686_7_gram589_right_eq box27686_7_gram590_checked box27686_7_gram593_checked

def box27686_7_gram579 : Tree 12 := .split 7 0x3210213032102173213032707031 1 10 (87828585099816) box27686_7_gram580 box27686_7_gram589
theorem box27686_7_gram579_checked : box27686_7_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram573_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram579_run box27686_7_gram579_left_eq box27686_7_gram579_right_eq box27686_7_gram580_checked box27686_7_gram589_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
