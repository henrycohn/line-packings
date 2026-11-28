module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_14_gram54_run : box14881_14_gram34_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram34_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram34_right

private def box14881_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram34_right 0 0 3 11 (-87110919135924) false).map Grid.toRows)
private def box14881_14_gram54_left : Option (Grid 12) := box14881_14_gram54_leftRows.map Grid.ofRows
private theorem box14881_14_gram54_left_eq : splitChild? row14881Orientation.signs box14881_14_gram34_right 0 0 3 11 (-87110919135924) false = box14881_14_gram54_left := by decide +kernel

private def box14881_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram34_right 0 0 3 11 (-87110919135924) true).map Grid.toRows)
private def box14881_14_gram54_right : Option (Grid 12) := box14881_14_gram54_rightRows.map Grid.ofRows
private theorem box14881_14_gram54_right_eq : splitChild? row14881Orientation.signs box14881_14_gram34_right 0 0 3 11 (-87110919135924) true = box14881_14_gram54_right := by decide +kernel

private def box14881_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram54_left.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_14_gram55_run0 : Option (Grid 12) := box14881_14_gram55_run0Rows.map Grid.ofRows
private theorem box14881_14_gram55_run0_eq : (box14881_14_gram54_left.bind (run row14881Orientation.signs 1 0xb031)) = box14881_14_gram55_run0 := by decide +kernel

private theorem box14881_14_gram55_run : box14881_14_gram54_left.bind (run row14881Orientation.signs 1 0xb031) = box14881_14_gram55_run0 :=
  box14881_14_gram55_run0_eq

def box14881_14_gram55 : Tree 12 := .close 1 0xb031
private theorem box14881_14_gram55_checked : box14881_14_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram55_run (by decide +kernel)

private def box14881_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram54_right.bind (run row14881Orientation.signs 8 0x95b375b353b8a59897b395b351b3b983))).map Grid.toRows)
private def box14881_14_gram56_run0 : Option (Grid 12) := box14881_14_gram56_run0Rows.map Grid.ofRows
private theorem box14881_14_gram56_run0_eq : (box14881_14_gram54_right.bind (run row14881Orientation.signs 8 0x95b375b353b8a59897b395b351b3b983)) = box14881_14_gram56_run0 := by decide +kernel

private theorem box14881_14_gram56_run : box14881_14_gram54_right.bind (run row14881Orientation.signs 8 0x95b375b353b8a59897b395b351b3b983) = box14881_14_gram56_run0 :=
  box14881_14_gram56_run0_eq

private def box14881_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram56_run0 0 0 1 11 (122122749332619) false).map Grid.toRows)
private def box14881_14_gram56_left : Option (Grid 12) := box14881_14_gram56_leftRows.map Grid.ofRows
private theorem box14881_14_gram56_left_eq : splitChild? row14881Orientation.signs box14881_14_gram56_run0 0 0 1 11 (122122749332619) false = box14881_14_gram56_left := by decide +kernel

private def box14881_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram56_run0 0 0 1 11 (122122749332619) true).map Grid.toRows)
private def box14881_14_gram56_right : Option (Grid 12) := box14881_14_gram56_rightRows.map Grid.ofRows
private theorem box14881_14_gram56_right_eq : splitChild? row14881Orientation.signs box14881_14_gram56_run0 0 0 1 11 (122122749332619) true = box14881_14_gram56_right := by decide +kernel

private def box14881_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram56_left.bind (run row14881Orientation.signs 3 0x54b354b143b1))).map Grid.toRows)
private def box14881_14_gram57_run0 : Option (Grid 12) := box14881_14_gram57_run0Rows.map Grid.ofRows
private theorem box14881_14_gram57_run0_eq : (box14881_14_gram56_left.bind (run row14881Orientation.signs 3 0x54b354b143b1)) = box14881_14_gram57_run0 := by decide +kernel

private theorem box14881_14_gram57_run : box14881_14_gram56_left.bind (run row14881Orientation.signs 3 0x54b354b143b1) = box14881_14_gram57_run0 :=
  box14881_14_gram57_run0_eq

private def box14881_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram57_run0 0 0 3 11 (-82801925125858) false).map Grid.toRows)
private def box14881_14_gram57_left : Option (Grid 12) := box14881_14_gram57_leftRows.map Grid.ofRows
private theorem box14881_14_gram57_left_eq : splitChild? row14881Orientation.signs box14881_14_gram57_run0 0 0 3 11 (-82801925125858) false = box14881_14_gram57_left := by decide +kernel

private def box14881_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram57_run0 0 0 3 11 (-82801925125858) true).map Grid.toRows)
private def box14881_14_gram57_right : Option (Grid 12) := box14881_14_gram57_rightRows.map Grid.ofRows
private theorem box14881_14_gram57_right_eq : splitChild? row14881Orientation.signs box14881_14_gram57_run0 0 0 3 11 (-82801925125858) true = box14881_14_gram57_right := by decide +kernel

private def box14881_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram57_left.bind (run row14881Orientation.signs 32 0x957696a46453653264a996b796756375653232b06375b253659292b032b094b76397b29595b375b354b3978392b053b896b7b295928587b395b374b392b3b983745343b1b031))).map Grid.toRows)
private def box14881_14_gram58_run0 : Option (Grid 12) := box14881_14_gram58_run0Rows.map Grid.ofRows
private theorem box14881_14_gram58_run0_eq : (box14881_14_gram57_left.bind (run row14881Orientation.signs 32 0x957696a46453653264a996b796756375653232b06375b253659292b032b094b76397b29595b375b354b3978392b053b896b7b295928587b395b374b392b3b983745343b1b031)) = box14881_14_gram58_run0 := by decide +kernel

private def box14881_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram58_run0.bind (run row14881Orientation.signs 3 0x957696a46453))).map Grid.toRows)
private def box14881_14_gram58_run32 : Option (Grid 12) := box14881_14_gram58_run32Rows.map Grid.ofRows
private theorem box14881_14_gram58_run32_eq : (box14881_14_gram58_run0.bind (run row14881Orientation.signs 3 0x957696a46453)) = box14881_14_gram58_run32 := by decide +kernel

private theorem box14881_14_gram58_run : box14881_14_gram57_left.bind (run row14881Orientation.signs 35 0x957696a46453653264a996b796756375653232b06375b253659292b032b094b76397b29595b375b354b3978392b053b896b7b295928587b395b374b392b3b983745343b1b031) = box14881_14_gram58_run32 :=
  run_from_eq row14881Orientation.signs 32 3 0x957696a46453653264a996b796756375653232b06375b253659292b032b094b76397b29595b375b354b3978392b053b896b7b295928587b395b374b392b3b983745343b1b031 box14881_14_gram58_run0_eq (box14881_14_gram58_run32_eq)

def box14881_14_gram58 : Tree 12 := .close 35 0x957696a46453653264a996b796756375653232b06375b253659292b032b094b76397b29595b375b354b3978392b053b896b7b295928587b395b374b392b3b983745343b1b031
private theorem box14881_14_gram58_checked : box14881_14_gram58.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram58_run (by decide +kernel)

private def box14881_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram57_right.bind (run row14881Orientation.signs 32 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b0637565326375b253659292b032b0b25342b032b096b7b2957295b675605292b06397b29595b375b3978365738073507392b053b8b295928587b395b392b3b093b983b073))).map Grid.toRows)
private def box14881_14_gram59_run0 : Option (Grid 12) := box14881_14_gram59_run0Rows.map Grid.ofRows
private theorem box14881_14_gram59_run0_eq : (box14881_14_gram57_right.bind (run row14881Orientation.signs 32 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b0637565326375b253659292b032b0b25342b032b096b7b2957295b675605292b06397b29595b375b3978365738073507392b053b8b295928587b395b392b3b093b983b073)) = box14881_14_gram59_run0 := by decide +kernel

private def box14881_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram59_run0.bind (run row14881Orientation.signs 22 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b063756532))).map Grid.toRows)
private def box14881_14_gram59_run32 : Option (Grid 12) := box14881_14_gram59_run32Rows.map Grid.ofRows
private theorem box14881_14_gram59_run32_eq : (box14881_14_gram59_run0.bind (run row14881Orientation.signs 22 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b063756532)) = box14881_14_gram59_run32 := by decide +kernel

private theorem box14881_14_gram59_run : box14881_14_gram57_right.bind (run row14881Orientation.signs 54 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b0637565326375b253659292b032b0b25342b032b096b7b2957295b675605292b06397b29595b375b3978365738073507392b053b8b295928587b395b392b3b093b983b073) = box14881_14_gram59_run32 :=
  run_from_eq row14881Orientation.signs 32 22 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b0637565326375b253659292b032b0b25342b032b096b7b2957295b675605292b06397b29595b375b3978365738073507392b053b8b295928587b395b392b3b093b983b073 box14881_14_gram59_run0_eq (box14881_14_gram59_run32_eq)

private def box14881_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram59_run32 0 0 1 11 (118568393300304) false).map Grid.toRows)
private def box14881_14_gram59_left : Option (Grid 12) := box14881_14_gram59_leftRows.map Grid.ofRows
private theorem box14881_14_gram59_left_eq : splitChild? row14881Orientation.signs box14881_14_gram59_run32 0 0 1 11 (118568393300304) false = box14881_14_gram59_left := by decide +kernel

private def box14881_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram59_run32 0 0 1 11 (118568393300304) true).map Grid.toRows)
private def box14881_14_gram59_right : Option (Grid 12) := box14881_14_gram59_rightRows.map Grid.ofRows
private theorem box14881_14_gram59_right_eq : splitChild? row14881Orientation.signs box14881_14_gram59_run32 0 0 1 11 (118568393300304) true = box14881_14_gram59_right := by decide +kernel

private def box14881_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram59_left.bind (run row14881Orientation.signs 32 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b031))).map Grid.toRows)
private def box14881_14_gram60_run0 : Option (Grid 12) := box14881_14_gram60_run0Rows.map Grid.ofRows
private theorem box14881_14_gram60_run0_eq : (box14881_14_gram59_left.bind (run row14881Orientation.signs 32 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b031)) = box14881_14_gram60_run0 := by decide +kernel

private def box14881_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram60_run0.bind (run row14881Orientation.signs 32 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a6))).map Grid.toRows)
private def box14881_14_gram60_run32 : Option (Grid 12) := box14881_14_gram60_run32Rows.map Grid.ofRows
private theorem box14881_14_gram60_run32_eq : (box14881_14_gram60_run0.bind (run row14881Orientation.signs 32 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a6)) = box14881_14_gram60_run32 := by decide +kernel

private def box14881_14_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram60_run32.bind (run row14881Orientation.signs 21 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453))).map Grid.toRows)
private def box14881_14_gram60_run64 : Option (Grid 12) := box14881_14_gram60_run64Rows.map Grid.ofRows
private theorem box14881_14_gram60_run64_eq : (box14881_14_gram60_run32.bind (run row14881Orientation.signs 21 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453)) = box14881_14_gram60_run64 := by decide +kernel

private theorem box14881_14_gram60_run : box14881_14_gram59_left.bind (run row14881Orientation.signs 85 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b031) = box14881_14_gram60_run64 :=
  run_from_eq row14881Orientation.signs 32 53 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b031 box14881_14_gram60_run0_eq (run_from_eq row14881Orientation.signs 32 21 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a6 box14881_14_gram60_run32_eq (box14881_14_gram60_run64_eq))

def box14881_14_gram60 : Tree 12 := .close 85 0x754374627432643242b1726161802130321043b964a996b786b794a6427661b421b496a44263b6536453b2536532608161802130321064a996b794a6637561b421b496a4b6536453b2536532213064a996b794a6427663756084b6536453653232b064a996b786b794a66375b6536453b253653232b064a996b794a66375b6536453b253653232b064a996b76375b6537453b253653232b09480637594b354b3653274b143b140b1b031
private theorem box14881_14_gram60_checked : box14881_14_gram60.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram60_run (by decide +kernel)

private def box14881_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram59_right.bind (run row14881Orientation.signs 16 0x64a996b794a6b6759675b6536453653232b064a996b794b354b3b65343b1b031))).map Grid.toRows)
private def box14881_14_gram61_run0 : Option (Grid 12) := box14881_14_gram61_run0Rows.map Grid.ofRows
private theorem box14881_14_gram61_run0_eq : (box14881_14_gram59_right.bind (run row14881Orientation.signs 16 0x64a996b794a6b6759675b6536453653232b064a996b794b354b3b65343b1b031)) = box14881_14_gram61_run0 := by decide +kernel

private theorem box14881_14_gram61_run : box14881_14_gram59_right.bind (run row14881Orientation.signs 16 0x64a996b794a6b6759675b6536453653232b064a996b794b354b3b65343b1b031) = box14881_14_gram61_run0 :=
  box14881_14_gram61_run0_eq

def box14881_14_gram61 : Tree 12 := .close 16 0x64a996b794a6b6759675b6536453653232b064a996b794b354b3b65343b1b031
private theorem box14881_14_gram61_checked : box14881_14_gram61.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram61_run (by decide +kernel)

def box14881_14_gram59 : Tree 12 := .split 54 0x6375b253653232b06375b253653232b06375b253653232b06375b2536532637565326375653232b0637565326375b253659292b032b0b25342b032b096b7b2957295b675605292b06397b29595b375b3978365738073507392b053b8b295928587b395b392b3b093b983b073 1 11 (118568393300304) box14881_14_gram60 box14881_14_gram61
private theorem box14881_14_gram59_checked : box14881_14_gram59.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram59_run box14881_14_gram59_left_eq box14881_14_gram59_right_eq box14881_14_gram60_checked box14881_14_gram61_checked

def box14881_14_gram57 : Tree 12 := .split 3 0x54b354b143b1 3 11 (-82801925125858) box14881_14_gram58 box14881_14_gram59
private theorem box14881_14_gram57_checked : box14881_14_gram57.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram57_run box14881_14_gram57_left_eq box14881_14_gram57_right_eq box14881_14_gram58_checked box14881_14_gram59_checked

private def box14881_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram56_right.bind (run row14881Orientation.signs 32 0xb42042a992b772a6a276a795a29592b3b25372534253a543a59292b032b0a395a29592b3b2539253a54394b032b0b25032404210a39494b354b342b390b350b3948350b243b140b1b031))).map Grid.toRows)
private def box14881_14_gram62_run0 : Option (Grid 12) := box14881_14_gram62_run0Rows.map Grid.ofRows
private theorem box14881_14_gram62_run0_eq : (box14881_14_gram56_right.bind (run row14881Orientation.signs 32 0xb42042a992b772a6a276a795a29592b3b25372534253a543a59292b032b0a395a29592b3b2539253a54394b032b0b25032404210a39494b354b342b390b350b3948350b243b140b1b031)) = box14881_14_gram62_run0 := by decide +kernel

private def box14881_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram62_run0.bind (run row14881Orientation.signs 5 0xb42042a992b772a6a276))).map Grid.toRows)
private def box14881_14_gram62_run32 : Option (Grid 12) := box14881_14_gram62_run32Rows.map Grid.ofRows
private theorem box14881_14_gram62_run32_eq : (box14881_14_gram62_run0.bind (run row14881Orientation.signs 5 0xb42042a992b772a6a276)) = box14881_14_gram62_run32 := by decide +kernel

private theorem box14881_14_gram62_run : box14881_14_gram56_right.bind (run row14881Orientation.signs 37 0xb42042a992b772a6a276a795a29592b3b25372534253a543a59292b032b0a395a29592b3b2539253a54394b032b0b25032404210a39494b354b342b390b350b3948350b243b140b1b031) = box14881_14_gram62_run32 :=
  run_from_eq row14881Orientation.signs 32 5 0xb42042a992b772a6a276a795a29592b3b25372534253a543a59292b032b0a395a29592b3b2539253a54394b032b0b25032404210a39494b354b342b390b350b3948350b243b140b1b031 box14881_14_gram62_run0_eq (box14881_14_gram62_run32_eq)

def box14881_14_gram62 : Tree 12 := .close 37 0xb42042a992b772a6a276a795a29592b3b25372534253a543a59292b032b0a395a29592b3b2539253a54394b032b0b25032404210a39494b354b342b390b350b3948350b243b140b1b031
private theorem box14881_14_gram62_checked : box14881_14_gram62.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram62_run (by decide +kernel)

def box14881_14_gram56 : Tree 12 := .split 8 0x95b375b353b8a59897b395b351b3b983 1 11 (122122749332619) box14881_14_gram57 box14881_14_gram62
private theorem box14881_14_gram56_checked : box14881_14_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram56_run box14881_14_gram56_left_eq box14881_14_gram56_right_eq box14881_14_gram57_checked box14881_14_gram62_checked

def box14881_14_gram54 : Tree 12 := .split 0 0x0 3 11 (-87110919135924) box14881_14_gram55 box14881_14_gram56
theorem box14881_14_gram54_checked : box14881_14_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram54_run box14881_14_gram54_left_eq box14881_14_gram54_right_eq box14881_14_gram55_checked box14881_14_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
