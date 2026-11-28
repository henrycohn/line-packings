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
private def box27686_30_gram2867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2851_right.bind (run row27686Orientation.signs 8 0x21303210213050733271705197317531))).map Grid.toRows)
private def box27686_30_gram2867_run0 : Option (Grid 12) := box27686_30_gram2867_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2867_run0_eq : (box27686_30_gram2851_right.bind (run row27686Orientation.signs 8 0x21303210213050733271705197317531)) = box27686_30_gram2867_run0 := by decide +kernel

private theorem box27686_30_gram2867_run : box27686_30_gram2851_right.bind (run row27686Orientation.signs 8 0x21303210213050733271705197317531) = box27686_30_gram2867_run0 :=
  box27686_30_gram2867_run0_eq

private def box27686_30_gram2867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2867_run0 0 0 1 10 (130922616308685) false).map Grid.toRows)
private def box27686_30_gram2867_left : Option (Grid 12) := box27686_30_gram2867_leftRows.map Grid.ofRows
private theorem box27686_30_gram2867_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2867_run0 0 0 1 10 (130922616308685) false = box27686_30_gram2867_left := by decide +kernel

private def box27686_30_gram2867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2867_run0 0 0 1 10 (130922616308685) true).map Grid.toRows)
private def box27686_30_gram2867_right : Option (Grid 12) := box27686_30_gram2867_rightRows.map Grid.ofRows
private theorem box27686_30_gram2867_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2867_run0 0 0 1 10 (130922616308685) true = box27686_30_gram2867_right := by decide +kernel

private theorem box27686_30_gram2868_run : box27686_30_gram2867_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2867_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2867_left

private def box27686_30_gram2868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2867_left 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2868_left : Option (Grid 12) := box27686_30_gram2868_leftRows.map Grid.ofRows
private theorem box27686_30_gram2868_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2867_left 0 0 1 7 (-84639442869885) false = box27686_30_gram2868_left := by decide +kernel

private def box27686_30_gram2868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2867_left 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2868_right : Option (Grid 12) := box27686_30_gram2868_rightRows.map Grid.ofRows
private theorem box27686_30_gram2868_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2867_left 0 0 1 7 (-84639442869885) true = box27686_30_gram2868_right := by decide +kernel

private def box27686_30_gram2869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2868_left.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_30_gram2869_run0 : Option (Grid 12) := box27686_30_gram2869_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2869_run0_eq : (box27686_30_gram2868_left.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_30_gram2869_run0 := by decide +kernel

private theorem box27686_30_gram2869_run : box27686_30_gram2868_left.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_30_gram2869_run0 :=
  box27686_30_gram2869_run0_eq

def box27686_30_gram2869 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_30_gram2869_checked : box27686_30_gram2869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2868_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2869_run (by decide +kernel)

private def box27686_30_gram2870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2868_right.bind (run row27686Orientation.signs 25 0x7653637298a0a9408073765363726152213087a35273a3514351a05150314031327054715371705175a1a471637143717031))).map Grid.toRows)
private def box27686_30_gram2870_run0 : Option (Grid 12) := box27686_30_gram2870_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2870_run0_eq : (box27686_30_gram2868_right.bind (run row27686Orientation.signs 25 0x7653637298a0a9408073765363726152213087a35273a3514351a05150314031327054715371705175a1a471637143717031)) = box27686_30_gram2870_run0 := by decide +kernel

private theorem box27686_30_gram2870_run : box27686_30_gram2868_right.bind (run row27686Orientation.signs 25 0x7653637298a0a9408073765363726152213087a35273a3514351a05150314031327054715371705175a1a471637143717031) = box27686_30_gram2870_run0 :=
  box27686_30_gram2870_run0_eq

private def box27686_30_gram2870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2870_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram2870_left : Option (Grid 12) := box27686_30_gram2870_leftRows.map Grid.ofRows
private theorem box27686_30_gram2870_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2870_run0 0 0 3 7 (86332350202833) false = box27686_30_gram2870_left := by decide +kernel

private def box27686_30_gram2870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2870_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram2870_right : Option (Grid 12) := box27686_30_gram2870_rightRows.map Grid.ofRows
private theorem box27686_30_gram2870_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2870_run0 0 0 3 7 (86332350202833) true = box27686_30_gram2870_right := by decide +kernel

private def box27686_30_gram2871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2870_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b8967561759843967195718621762184a082a09740213061758073615287a1762187a384938193a273527391437632a371437170313270))).map Grid.toRows)
private def box27686_30_gram2871_run0 : Option (Grid 12) := box27686_30_gram2871_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2871_run0_eq : (box27686_30_gram2870_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b8967561759843967195718621762184a082a09740213061758073615287a1762187a384938193a273527391437632a371437170313270)) = box27686_30_gram2871_run0 := by decide +kernel

private theorem box27686_30_gram2871_run : box27686_30_gram2870_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b8967561759843967195718621762184a082a09740213061758073615287a1762187a384938193a273527391437632a371437170313270) = box27686_30_gram2871_run0 :=
  box27686_30_gram2871_run0_eq

def box27686_30_gram2871 : Tree 12 := .close 32 0x98b69671862186b996b8967561759843967195718621762184a082a09740213061758073615287a1762187a384938193a273527391437632a371437170313270
private theorem box27686_30_gram2871_checked : box27686_30_gram2871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2870_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2871_run (by decide +kernel)

private def box27686_30_gram2872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2870_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762187a084a082a0213086b99675617596a3a07380739843954363529571a271762187a084a03270615097402130a675a37584938193a2735273a07380736073914363527632a37163715371437132717531703187a0))).map Grid.toRows)
private def box27686_30_gram2872_run0 : Option (Grid 12) := box27686_30_gram2872_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2872_run0_eq : (box27686_30_gram2870_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762187a084a082a0213086b99675617596a3a07380739843954363529571a271762187a084a03270615097402130a675a37584938193a2735273a07380736073914363527632a37163715371437132717531703187a0)) = box27686_30_gram2872_run0 := by decide +kernel

private def box27686_30_gram2872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2872_run0.bind (run row27686Orientation.signs 16 0x98b69675978398438621762187a084a082a0213086b99675617596a3a0738073))).map Grid.toRows)
private def box27686_30_gram2872_run32 : Option (Grid 12) := box27686_30_gram2872_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2872_run32_eq : (box27686_30_gram2872_run0.bind (run row27686Orientation.signs 16 0x98b69675978398438621762187a084a082a0213086b99675617596a3a0738073)) = box27686_30_gram2872_run32 := by decide +kernel

private theorem box27686_30_gram2872_run : box27686_30_gram2870_right.bind (run row27686Orientation.signs 48 0x98b69675978398438621762187a084a082a0213086b99675617596a3a07380739843954363529571a271762187a084a03270615097402130a675a37584938193a2735273a07380736073914363527632a37163715371437132717531703187a0) = box27686_30_gram2872_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69675978398438621762187a084a082a0213086b99675617596a3a07380739843954363529571a271762187a084a03270615097402130a675a37584938193a2735273a07380736073914363527632a37163715371437132717531703187a0 box27686_30_gram2872_run0_eq (box27686_30_gram2872_run32_eq)

def box27686_30_gram2872 : Tree 12 := .close 48 0x98b69675978398438621762187a084a082a0213086b99675617596a3a07380739843954363529571a271762187a084a03270615097402130a675a37584938193a2735273a07380736073914363527632a37163715371437132717531703187a0
private theorem box27686_30_gram2872_checked : box27686_30_gram2872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2870_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2872_run (by decide +kernel)

def box27686_30_gram2870 : Tree 12 := .split 25 0x7653637298a0a9408073765363726152213087a35273a3514351a05150314031327054715371705175a1a471637143717031 3 7 (86332350202833) box27686_30_gram2871 box27686_30_gram2872
private theorem box27686_30_gram2870_checked : box27686_30_gram2870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2868_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2870_run box27686_30_gram2870_left_eq box27686_30_gram2870_right_eq box27686_30_gram2871_checked box27686_30_gram2872_checked

def box27686_30_gram2868 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2869 box27686_30_gram2870
private theorem box27686_30_gram2868_checked : box27686_30_gram2868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2867_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2868_run box27686_30_gram2868_left_eq box27686_30_gram2868_right_eq box27686_30_gram2869_checked box27686_30_gram2870_checked

private def box27686_30_gram2873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2867_right.bind (run row27686Orientation.signs 7 0x6320602184a787a175a1a471a051))).map Grid.toRows)
private def box27686_30_gram2873_run0 : Option (Grid 12) := box27686_30_gram2873_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2873_run0_eq : (box27686_30_gram2867_right.bind (run row27686Orientation.signs 7 0x6320602184a787a175a1a471a051)) = box27686_30_gram2873_run0 := by decide +kernel

private theorem box27686_30_gram2873_run : box27686_30_gram2867_right.bind (run row27686Orientation.signs 7 0x6320602184a787a175a1a471a051) = box27686_30_gram2873_run0 :=
  box27686_30_gram2873_run0_eq

private def box27686_30_gram2873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2873_run0 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2873_left : Option (Grid 12) := box27686_30_gram2873_leftRows.map Grid.ofRows
private theorem box27686_30_gram2873_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2873_run0 0 0 1 7 (-84639442869885) false = box27686_30_gram2873_left := by decide +kernel

private def box27686_30_gram2873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2873_run0 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2873_right : Option (Grid 12) := box27686_30_gram2873_rightRows.map Grid.ofRows
private theorem box27686_30_gram2873_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2873_run0 0 0 1 7 (-84639442869885) true = box27686_30_gram2873_right := by decide +kernel

private def box27686_30_gram2874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2873_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_30_gram2874_run0 : Option (Grid 12) := box27686_30_gram2874_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2874_run0_eq : (box27686_30_gram2873_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_30_gram2874_run0 := by decide +kernel

private theorem box27686_30_gram2874_run : box27686_30_gram2873_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_30_gram2874_run0 :=
  box27686_30_gram2874_run0_eq

def box27686_30_gram2874 : Tree 12 := .close 2 0xa7517531
private theorem box27686_30_gram2874_checked : box27686_30_gram2874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2873_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2874_run (by decide +kernel)

private def box27686_30_gram2875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2873_right.bind (run row27686Orientation.signs 32 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a787a3a27361527632a451a3514351a05154315031403184a032705273a073765363725471537170515031327043a78073765375a1a471a3716371537170517031))).map Grid.toRows)
private def box27686_30_gram2875_run0 : Option (Grid 12) := box27686_30_gram2875_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2875_run0_eq : (box27686_30_gram2873_right.bind (run row27686Orientation.signs 32 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a787a3a27361527632a451a3514351a05154315031403184a032705273a073765363725471537170515031327043a78073765375a1a471a3716371537170517031)) = box27686_30_gram2875_run0 := by decide +kernel

private def box27686_30_gram2875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2875_run0.bind (run row27686Orientation.signs 32 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a7))).map Grid.toRows)
private def box27686_30_gram2875_run32 : Option (Grid 12) := box27686_30_gram2875_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2875_run32_eq : (box27686_30_gram2875_run0.bind (run row27686Orientation.signs 32 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a7)) = box27686_30_gram2875_run32 := by decide +kernel

private def box27686_30_gram2875_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2875_run32.bind (run row27686Orientation.signs 32 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a0))).map Grid.toRows)
private def box27686_30_gram2875_run64 : Option (Grid 12) := box27686_30_gram2875_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2875_run64_eq : (box27686_30_gram2875_run32.bind (run row27686Orientation.signs 32 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a0)) = box27686_30_gram2875_run64 := by decide +kernel

private def box27686_30_gram2875_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2875_run64.bind (run row27686Orientation.signs 3 0x98b696839843))).map Grid.toRows)
private def box27686_30_gram2875_run96 : Option (Grid 12) := box27686_30_gram2875_run96Rows.map Grid.ofRows
private theorem box27686_30_gram2875_run96_eq : (box27686_30_gram2875_run64.bind (run row27686Orientation.signs 3 0x98b696839843)) = box27686_30_gram2875_run96 := by decide +kernel

private theorem box27686_30_gram2875_run : box27686_30_gram2873_right.bind (run row27686Orientation.signs 99 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a787a3a27361527632a451a3514351a05154315031403184a032705273a073765363725471537170515031327043a78073765375a1a471a3716371537170517031) = box27686_30_gram2875_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a787a3a27361527632a451a3514351a05154315031403184a032705273a073765363725471537170515031327043a78073765375a1a471a3716371537170517031 box27686_30_gram2875_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a7 box27686_30_gram2875_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a0 box27686_30_gram2875_run64_eq (box27686_30_gram2875_run96_eq)))

def box27686_30_gram2875 : Tree 12 := .close 99 0x98b696839843862184a082a086b996b898b661a56375819380739843a671967140318621762187a084a082a0974086b996b861a59675807398439143a6718621762187a084a082a086b943a796756175819380739843954391439571a45154314031762198a087a084a0974043a76175849380739143a451543140317621a9409840213043a787a3a27361527632a451a3514351a05154315031403184a032705273a073765363725471537170515031327043a78073765375a1a471a3716371537170517031
private theorem box27686_30_gram2875_checked : box27686_30_gram2875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2873_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2875_run (by decide +kernel)

def box27686_30_gram2873 : Tree 12 := .split 7 0x6320602184a787a175a1a471a051 1 7 (-84639442869885) box27686_30_gram2874 box27686_30_gram2875
private theorem box27686_30_gram2873_checked : box27686_30_gram2873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2867_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2873_run box27686_30_gram2873_left_eq box27686_30_gram2873_right_eq box27686_30_gram2874_checked box27686_30_gram2875_checked

def box27686_30_gram2867 : Tree 12 := .split 8 0x21303210213050733271705197317531 1 10 (130922616308685) box27686_30_gram2868 box27686_30_gram2873
theorem box27686_30_gram2867_checked : box27686_30_gram2867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2851_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2867_run box27686_30_gram2867_left_eq box27686_30_gram2867_right_eq box27686_30_gram2868_checked box27686_30_gram2873_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
