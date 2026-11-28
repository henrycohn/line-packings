module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram783_right.bind (run row27686Orientation.signs 16 0x9840849398a38471973140313270a94084a787a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram795_run0 : Option (Grid 12) := box27686_31_gram795_run0Rows.map Grid.ofRows
private theorem box27686_31_gram795_run0_eq : (box27686_31_gram783_right.bind (run row27686Orientation.signs 16 0x9840849398a38471973140313270a94084a787a380a3a073a471a37143717031)) = box27686_31_gram795_run0 := by decide +kernel

private theorem box27686_31_gram795_run : box27686_31_gram783_right.bind (run row27686Orientation.signs 16 0x9840849398a38471973140313270a94084a787a380a3a073a471a37143717031) = box27686_31_gram795_run0 :=
  box27686_31_gram795_run0_eq

private def box27686_31_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram795_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram795_left : Option (Grid 12) := box27686_31_gram795_leftRows.map Grid.ofRows
private theorem box27686_31_gram795_left_eq : splitChild? row27686Orientation.signs box27686_31_gram795_run0 0 0 1 10 (152168384766561) false = box27686_31_gram795_left := by decide +kernel

private def box27686_31_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram795_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram795_right : Option (Grid 12) := box27686_31_gram795_rightRows.map Grid.ofRows
private theorem box27686_31_gram795_right_eq : splitChild? row27686Orientation.signs box27686_31_gram795_run0 0 0 1 10 (152168384766561) true = box27686_31_gram795_right := by decide +kernel

private def box27686_31_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram795_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_31_gram796_run0 : Option (Grid 12) := box27686_31_gram796_run0Rows.map Grid.ofRows
private theorem box27686_31_gram796_run0_eq : (box27686_31_gram795_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_31_gram796_run0 := by decide +kernel

private theorem box27686_31_gram796_run : box27686_31_gram795_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_31_gram796_run0 :=
  box27686_31_gram796_run0_eq

private def box27686_31_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram796_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram796_left : Option (Grid 12) := box27686_31_gram796_leftRows.map Grid.ofRows
private theorem box27686_31_gram796_left_eq : splitChild? row27686Orientation.signs box27686_31_gram796_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram796_left := by decide +kernel

private def box27686_31_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram796_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram796_right : Option (Grid 12) := box27686_31_gram796_rightRows.map Grid.ofRows
private theorem box27686_31_gram796_right_eq : splitChild? row27686Orientation.signs box27686_31_gram796_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram796_right := by decide +kernel

private def box27686_31_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram796_left.bind (run row27686Orientation.signs 18 0xa940632090a36052a051a940527381734031327087a375a3a0735073a371537143717031))).map Grid.toRows)
private def box27686_31_gram797_run0 : Option (Grid 12) := box27686_31_gram797_run0Rows.map Grid.ofRows
private theorem box27686_31_gram797_run0_eq : (box27686_31_gram796_left.bind (run row27686Orientation.signs 18 0xa940632090a36052a051a940527381734031327087a375a3a0735073a371537143717031)) = box27686_31_gram797_run0 := by decide +kernel

private theorem box27686_31_gram797_run : box27686_31_gram796_left.bind (run row27686Orientation.signs 18 0xa940632090a36052a051a940527381734031327087a375a3a0735073a371537143717031) = box27686_31_gram797_run0 :=
  box27686_31_gram797_run0_eq

private def box27686_31_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram797_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram797_left : Option (Grid 12) := box27686_31_gram797_leftRows.map Grid.ofRows
private theorem box27686_31_gram797_left_eq : splitChild? row27686Orientation.signs box27686_31_gram797_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram797_left := by decide +kernel

private def box27686_31_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram797_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram797_right : Option (Grid 12) := box27686_31_gram797_rightRows.map Grid.ofRows
private theorem box27686_31_gram797_right_eq : splitChild? row27686Orientation.signs box27686_31_gram797_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram797_right := by decide +kernel

private def box27686_31_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram797_left.bind (run row27686Orientation.signs 32 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a9409740b39861a5b79492a390a38793b7839873a27352732173a6537653635260525371a051503140313270a940974087a375a390a35273a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram798_run0 : Option (Grid 12) := box27686_31_gram798_run0Rows.map Grid.ofRows
private theorem box27686_31_gram798_run0_eq : (box27686_31_gram797_left.bind (run row27686Orientation.signs 32 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a9409740b39861a5b79492a390a38793b7839873a27352732173a6537653635260525371a051503140313270a940974087a375a390a35273a073a371537143717031)) = box27686_31_gram798_run0 := by decide +kernel

private def box27686_31_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram798_run0.bind (run row27686Orientation.signs 22 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a940))).map Grid.toRows)
private def box27686_31_gram798_run32 : Option (Grid 12) := box27686_31_gram798_run32Rows.map Grid.ofRows
private theorem box27686_31_gram798_run32_eq : (box27686_31_gram798_run0.bind (run row27686Orientation.signs 22 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a940)) = box27686_31_gram798_run32 := by decide +kernel

private theorem box27686_31_gram798_run : box27686_31_gram797_left.bind (run row27686Orientation.signs 54 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a9409740b39861a5b79492a390a38793b7839873a27352732173a6537653635260525371a051503140313270a940974087a375a390a35273a073a371537143717031) = box27686_31_gram798_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a9409740b39861a5b79492a390a38793b7839873a27352732173a6537653635260525371a051503140313270a940974087a375a390a35273a073a371537143717031 box27686_31_gram798_run0_eq (box27686_31_gram798_run32_eq)

def box27686_31_gram798 : Tree 12 := .close 54 0x98b69652862186b995b6529661a592a398739673b573957382738173769263527632a621632192a09670a9409740b39861a5b79492a390a38793b7839873a27352732173a6537653635260525371a051503140313270a940974087a375a390a35273a073a371537143717031
private theorem box27686_31_gram798_checked : box27686_31_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram797_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram798_run (by decide +kernel)

private def box27686_31_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram797_right.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a2738273527381732173a6536352763287a19671537140313270a9409740914061a587a375a390a352738173a073a65376539143635287a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram799_run0 : Option (Grid 12) := box27686_31_gram799_run0Rows.map Grid.ofRows
private theorem box27686_31_gram799_run0_eq : (box27686_31_gram797_right.bind (run row27686Orientation.signs 32 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a2738273527381732173a6536352763287a19671537140313270a9409740914061a587a375a390a352738173a073a65376539143635287a175a1a471a3716371537143717031)) = box27686_31_gram799_run0 := by decide +kernel

private def box27686_31_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram799_run0.bind (run row27686Orientation.signs 26 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a27382735273))).map Grid.toRows)
private def box27686_31_gram799_run32 : Option (Grid 12) := box27686_31_gram799_run32Rows.map Grid.ofRows
private theorem box27686_31_gram799_run32_eq : (box27686_31_gram799_run0.bind (run row27686Orientation.signs 26 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a27382735273)) = box27686_31_gram799_run32 := by decide +kernel

private theorem box27686_31_gram799_run : box27686_31_gram797_right.bind (run row27686Orientation.signs 58 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a2738273527381732173a6536352763287a19671537140313270a9409740914061a587a375a390a352738173a073a65376539143635287a175a1a471a3716371537143717031) = box27686_31_gram799_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a2738273527381732173a6536352763287a19671537140313270a9409740914061a587a375a390a352738173a073a65376539143635287a175a1a471a3716371537143717031 box27686_31_gram799_run0_eq (box27686_31_gram799_run32_eq)

def box27686_31_gram799 : Tree 12 := .close 58 0x9562965292a0a94096b8529692a398739673957376926352a05150318621632192a0a940974086b961a590a39873a2738273527381732173a6536352763287a19671537140313270a9409740914061a587a375a390a352738173a073a65376539143635287a175a1a471a3716371537143717031
private theorem box27686_31_gram799_checked : box27686_31_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram797_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram799_run (by decide +kernel)

def box27686_31_gram797 : Tree 12 := .split 18 0xa940632090a36052a051a940527381734031327087a375a3a0735073a371537143717031 1 7 (-103255660246080) box27686_31_gram798 box27686_31_gram799
private theorem box27686_31_gram797_checked : box27686_31_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram796_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram797_run box27686_31_gram797_left_eq box27686_31_gram797_right_eq box27686_31_gram798_checked box27686_31_gram799_checked

private def box27686_31_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram796_right.bind (run row27686Orientation.signs 9 0xa9406320605250315273327075a353717031))).map Grid.toRows)
private def box27686_31_gram800_run0 : Option (Grid 12) := box27686_31_gram800_run0Rows.map Grid.ofRows
private theorem box27686_31_gram800_run0_eq : (box27686_31_gram796_right.bind (run row27686Orientation.signs 9 0xa9406320605250315273327075a353717031)) = box27686_31_gram800_run0 := by decide +kernel

private theorem box27686_31_gram800_run : box27686_31_gram796_right.bind (run row27686Orientation.signs 9 0xa9406320605250315273327075a353717031) = box27686_31_gram800_run0 :=
  box27686_31_gram800_run0_eq

private def box27686_31_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram800_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram800_left : Option (Grid 12) := box27686_31_gram800_leftRows.map Grid.ofRows
private theorem box27686_31_gram800_left_eq : splitChild? row27686Orientation.signs box27686_31_gram800_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram800_left := by decide +kernel

private def box27686_31_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram800_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram800_right : Option (Grid 12) := box27686_31_gram800_rightRows.map Grid.ofRows
private theorem box27686_31_gram800_right_eq : splitChild? row27686Orientation.signs box27686_31_gram800_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram800_right := by decide +kernel

private def box27686_31_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram800_left.bind (run row27686Orientation.signs 32 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a375a392a390a38793a27352732173a6537653635260525371a051a3415031403132a03270a940974075a390a3a2735273a073507375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram801_run0 : Option (Grid 12) := box27686_31_gram801_run0Rows.map Grid.ofRows
private theorem box27686_31_gram801_run0_eq : (box27686_31_gram800_left.bind (run row27686Orientation.signs 32 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a375a392a390a38793a27352732173a6537653635260525371a051a3415031403132a03270a940974075a390a3a2735273a073507375a1a471a371537143717031)) = box27686_31_gram801_run0 := by decide +kernel

private def box27686_31_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram801_run0.bind (run row27686Orientation.signs 25 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a3))).map Grid.toRows)
private def box27686_31_gram801_run32 : Option (Grid 12) := box27686_31_gram801_run32Rows.map Grid.ofRows
private theorem box27686_31_gram801_run32_eq : (box27686_31_gram801_run0.bind (run row27686Orientation.signs 25 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a3)) = box27686_31_gram801_run32 := by decide +kernel

private theorem box27686_31_gram801_run : box27686_31_gram800_left.bind (run row27686Orientation.signs 57 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a375a392a390a38793a27352732173a6537653635260525371a051a3415031403132a03270a940974075a390a3a2735273a073507375a1a471a371537143717031) = box27686_31_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a375a392a390a38793a27352732173a6537653635260525371a051a3415031403132a03270a940974075a390a3a2735273a073507375a1a471a371537143717031 box27686_31_gram801_run0_eq (box27686_31_gram801_run32_eq)

def box27686_31_gram801 : Tree 12 := .close 57 0x98b69652862186b9529661a592a3987396739573827381732173769263525371a621632192a032a09670a940974061a587a375a392a390a38793a27352732173a6537653635260525371a051a3415031403132a03270a940974075a390a3a2735273a073507375a1a471a371537143717031
private theorem box27686_31_gram801_checked : box27686_31_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram801_run (by decide +kernel)

private def box27686_31_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram800_right.bind (run row27686Orientation.signs 32 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a09670a940974061a592a390a3a27382735273817321735073a6537653635260525471537140313270a94087a375a390a35273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram802_run0 : Option (Grid 12) := box27686_31_gram802_run0Rows.map Grid.ofRows
private theorem box27686_31_gram802_run0_eq : (box27686_31_gram800_right.bind (run row27686Orientation.signs 32 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a09670a940974061a592a390a3a27382735273817321735073a6537653635260525471537140313270a94087a375a390a35273a07375a1a471a371537143717031)) = box27686_31_gram802_run0 := by decide +kernel

private def box27686_31_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram802_run0.bind (run row27686Orientation.signs 21 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a0))).map Grid.toRows)
private def box27686_31_gram802_run32 : Option (Grid 12) := box27686_31_gram802_run32Rows.map Grid.ofRows
private theorem box27686_31_gram802_run32_eq : (box27686_31_gram802_run0.bind (run row27686Orientation.signs 21 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a0)) = box27686_31_gram802_run32 := by decide +kernel

private theorem box27686_31_gram802_run : box27686_31_gram800_right.bind (run row27686Orientation.signs 53 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a09670a940974061a592a390a3a27382735273817321735073a6537653635260525471537140313270a94087a375a390a35273a07375a1a471a371537143717031) = box27686_31_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a09670a940974061a592a390a3a27382735273817321735073a6537653635260525471537140313270a94087a375a390a35273a07375a1a471a371537143717031 box27686_31_gram802_run0_eq (box27686_31_gram802_run32_eq)

def box27686_31_gram802 : Tree 12 := .close 53 0x97545493975395629652753292a0a94096b8529692a398739673957376926352a05150318621632192a09670a940974061a592a390a3a27382735273817321735073a6537653635260525471537140313270a94087a375a390a35273a07375a1a471a371537143717031
private theorem box27686_31_gram802_checked : box27686_31_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram802_run (by decide +kernel)

def box27686_31_gram800 : Tree 12 := .split 9 0xa9406320605250315273327075a353717031 1 7 (-103255660246080) box27686_31_gram801 box27686_31_gram802
private theorem box27686_31_gram800_checked : box27686_31_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram796_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram800_run box27686_31_gram800_left_eq box27686_31_gram800_right_eq box27686_31_gram801_checked box27686_31_gram802_checked

def box27686_31_gram796 : Tree 12 := .split 2 0x75a1a471 3 7 (-7054349415458) box27686_31_gram797 box27686_31_gram800
private theorem box27686_31_gram796_checked : box27686_31_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram796_run box27686_31_gram796_left_eq box27686_31_gram796_right_eq box27686_31_gram797_checked box27686_31_gram800_checked

private def box27686_31_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram795_right.bind (run row27686Orientation.signs 20 0xa940632090a3a273605232a0a2735273a031503132a0a940b3a875a3a2735371a341a03175a1a471))).map Grid.toRows)
private def box27686_31_gram803_run0 : Option (Grid 12) := box27686_31_gram803_run0Rows.map Grid.ofRows
private theorem box27686_31_gram803_run0_eq : (box27686_31_gram795_right.bind (run row27686Orientation.signs 20 0xa940632090a3a273605232a0a2735273a031503132a0a940b3a875a3a2735371a341a03175a1a471)) = box27686_31_gram803_run0 := by decide +kernel

private theorem box27686_31_gram803_run : box27686_31_gram795_right.bind (run row27686Orientation.signs 20 0xa940632090a3a273605232a0a2735273a031503132a0a940b3a875a3a2735371a341a03175a1a471) = box27686_31_gram803_run0 :=
  box27686_31_gram803_run0_eq

private def box27686_31_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram803_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram803_left : Option (Grid 12) := box27686_31_gram803_leftRows.map Grid.ofRows
private theorem box27686_31_gram803_left_eq : splitChild? row27686Orientation.signs box27686_31_gram803_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram803_left := by decide +kernel

private def box27686_31_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram803_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram803_right : Option (Grid 12) := box27686_31_gram803_rightRows.map Grid.ofRows
private theorem box27686_31_gram803_right_eq : splitChild? row27686Orientation.signs box27686_31_gram803_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram803_right := by decide +kernel

private def box27686_31_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram803_left.bind (run row27686Orientation.signs 32 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b7839873a27352732173a6536352605287a1ba815371a341a0315031403132a0a9409740a67587a375a381a390a3b193a2735273a0739143a37153714371703132a0))).map Grid.toRows)
private def box27686_31_gram804_run0 : Option (Grid 12) := box27686_31_gram804_run0Rows.map Grid.ofRows
private theorem box27686_31_gram804_run0_eq : (box27686_31_gram803_left.bind (run row27686Orientation.signs 32 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b7839873a27352732173a6536352605287a1ba815371a341a0315031403132a0a9409740a67587a375a381a390a3b193a2735273a0739143a37153714371703132a0)) = box27686_31_gram804_run0 := by decide +kernel

private def box27686_31_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram804_run0.bind (run row27686Orientation.signs 32 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b783))).map Grid.toRows)
private def box27686_31_gram804_run32 : Option (Grid 12) := box27686_31_gram804_run32Rows.map Grid.ofRows
private theorem box27686_31_gram804_run32_eq : (box27686_31_gram804_run0.bind (run row27686Orientation.signs 32 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b783)) = box27686_31_gram804_run32 := by decide +kernel

private def box27686_31_gram804_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram804_run32.bind (run row27686Orientation.signs 1 0x9562))).map Grid.toRows)
private def box27686_31_gram804_run64 : Option (Grid 12) := box27686_31_gram804_run64Rows.map Grid.ofRows
private theorem box27686_31_gram804_run64_eq : (box27686_31_gram804_run32.bind (run row27686Orientation.signs 1 0x9562)) = box27686_31_gram804_run64 := by decide +kernel

private theorem box27686_31_gram804_run : box27686_31_gram803_left.bind (run row27686Orientation.signs 65 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b7839873a27352732173a6536352605287a1ba815371a341a0315031403132a0a9409740a67587a375a381a390a3b193a2735273a0739143a37153714371703132a0) = box27686_31_gram804_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b7839873a27352732173a6536352605287a1ba815371a341a0315031403132a0a9409740a67587a375a381a390a3b193a2735273a0739143a37153714371703132a0 box27686_31_gram804_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b783 box27686_31_gram804_run32_eq (box27686_31_gram804_run64_eq))

def box27686_31_gram804 : Tree 12 := .close 65 0x9562926196b898b69652862186b995b661a596a392a39873b5739573a2738273527391732173a6536352632196a092a032a0a9409740b7a8b39887a381a390a3b7839873a27352732173a6536352605287a1ba815371a341a0315031403132a0a9409740a67587a375a381a390a3b193a2735273a0739143a37153714371703132a0
private theorem box27686_31_gram804_checked : box27686_31_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram804_run (by decide +kernel)

private def box27686_31_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram803_right.bind (run row27686Orientation.signs 32 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740914061a587a381a390a3b193a2738273527391732173a653765363525371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0))).map Grid.toRows)
private def box27686_31_gram805_run0 : Option (Grid 12) := box27686_31_gram805_run0Rows.map Grid.ofRows
private theorem box27686_31_gram805_run0_eq : (box27686_31_gram803_right.bind (run row27686Orientation.signs 32 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740914061a587a381a390a3b193a2738273527391732173a653765363525371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0)) = box27686_31_gram805_run0 := by decide +kernel

private def box27686_31_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram805_run0.bind (run row27686Orientation.signs 32 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740))).map Grid.toRows)
private def box27686_31_gram805_run32 : Option (Grid 12) := box27686_31_gram805_run32Rows.map Grid.ofRows
private theorem box27686_31_gram805_run32_eq : (box27686_31_gram805_run0.bind (run row27686Orientation.signs 32 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740)) = box27686_31_gram805_run32 := by decide +kernel

private def box27686_31_gram805_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram805_run32.bind (run row27686Orientation.signs 4 0x926592a39673a953))).map Grid.toRows)
private def box27686_31_gram805_run64 : Option (Grid 12) := box27686_31_gram805_run64Rows.map Grid.ofRows
private theorem box27686_31_gram805_run64_eq : (box27686_31_gram805_run32.bind (run row27686Orientation.signs 4 0x926592a39673a953)) = box27686_31_gram805_run64 := by decide +kernel

private theorem box27686_31_gram805_run : box27686_31_gram803_right.bind (run row27686Orientation.signs 68 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740914061a587a381a390a3b193a2738273527391732173a653765363525371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0) = box27686_31_gram805_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740914061a587a381a390a3b193a2738273527391732173a653765363525371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0 box27686_31_gram805_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740 box27686_31_gram805_run32_eq (box27686_31_gram805_run64_eq))

def box27686_31_gram805 : Tree 12 := .close 68 0x926592a39673a953975376929562965263b996b895b69673b5735273974086b9b7a8b39896a392a390a3b78398739573a273a653635287a1ba8196718621632192a032a0a9409740914061a587a381a390a3b193a2738273527391732173a653765363525371a341403132a0a9409740a67587a375a390a3a2735273a073637153714371703132a0
private theorem box27686_31_gram805_checked : box27686_31_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram805_run (by decide +kernel)

def box27686_31_gram803 : Tree 12 := .split 20 0xa940632090a3a273605232a0a2735273a031503132a0a940b3a875a3a2735371a341a03175a1a471 3 7 (-7054349415458) box27686_31_gram804 box27686_31_gram805
private theorem box27686_31_gram803_checked : box27686_31_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram803_run box27686_31_gram803_left_eq box27686_31_gram803_right_eq box27686_31_gram804_checked box27686_31_gram805_checked

def box27686_31_gram795 : Tree 12 := .split 16 0x9840849398a38471973140313270a94084a787a380a3a073a471a37143717031 1 10 (152168384766561) box27686_31_gram796 box27686_31_gram803
theorem box27686_31_gram795_checked : box27686_31_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram783_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram795_run box27686_31_gram795_left_eq box27686_31_gram795_right_eq box27686_31_gram796_checked box27686_31_gram803_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
