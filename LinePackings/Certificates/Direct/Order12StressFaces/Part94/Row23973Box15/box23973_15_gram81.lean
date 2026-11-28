module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Box15.Bounds

/-! # Gram checks for row 23973 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23973_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram80_left.bind (run row23973Orientation.signs 4 0x4251405150213210))).map Grid.toRows)
private def box23973_15_gram81_run0 : Option (Grid 12) := box23973_15_gram81_run0Rows.map Grid.ofRows
private theorem box23973_15_gram81_run0_eq : (box23973_15_gram80_left.bind (run row23973Orientation.signs 4 0x4251405150213210)) = box23973_15_gram81_run0 := by decide +kernel

private theorem box23973_15_gram81_run : box23973_15_gram80_left.bind (run row23973Orientation.signs 4 0x4251405150213210) = box23973_15_gram81_run0 :=
  box23973_15_gram81_run0_eq

private def box23973_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram81_run0 0 0 0 7 (203445842593809) false).map Grid.toRows)
private def box23973_15_gram81_left : Option (Grid 12) := box23973_15_gram81_leftRows.map Grid.ofRows
private theorem box23973_15_gram81_left_eq : splitChild? row23973Orientation.signs box23973_15_gram81_run0 0 0 0 7 (203445842593809) false = box23973_15_gram81_left := by decide +kernel

private def box23973_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram81_run0 0 0 0 7 (203445842593809) true).map Grid.toRows)
private def box23973_15_gram81_right : Option (Grid 12) := box23973_15_gram81_rightRows.map Grid.ofRows
private theorem box23973_15_gram81_right_eq : splitChild? row23973Orientation.signs box23973_15_gram81_run0 0 0 0 7 (203445842593809) true = box23973_15_gram81_right := by decide +kernel

private def box23973_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram81_left.bind (run row23973Orientation.signs 16 0xb154b042b781b571b271b1548132b781b57182718132b7818271813282717120))).map Grid.toRows)
private def box23973_15_gram82_run0 : Option (Grid 12) := box23973_15_gram82_run0Rows.map Grid.ofRows
private theorem box23973_15_gram82_run0_eq : (box23973_15_gram81_left.bind (run row23973Orientation.signs 16 0xb154b042b781b571b271b1548132b781b57182718132b7818271813282717120)) = box23973_15_gram82_run0 := by decide +kernel

private theorem box23973_15_gram82_run : box23973_15_gram81_left.bind (run row23973Orientation.signs 16 0xb154b042b781b571b271b1548132b781b57182718132b7818271813282717120) = box23973_15_gram82_run0 :=
  box23973_15_gram82_run0_eq

private def box23973_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram82_run0 0 0 1 2 (90633774629734) false).map Grid.toRows)
private def box23973_15_gram82_left : Option (Grid 12) := box23973_15_gram82_leftRows.map Grid.ofRows
private theorem box23973_15_gram82_left_eq : splitChild? row23973Orientation.signs box23973_15_gram82_run0 0 0 1 2 (90633774629734) false = box23973_15_gram82_left := by decide +kernel

private def box23973_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram82_run0 0 0 1 2 (90633774629734) true).map Grid.toRows)
private def box23973_15_gram82_right : Option (Grid 12) := box23973_15_gram82_rightRows.map Grid.ofRows
private theorem box23973_15_gram82_right_eq : splitChild? row23973Orientation.signs box23973_15_gram82_run0 0 0 1 2 (90633774629734) true = box23973_15_gram82_right := by decide +kernel

private def box23973_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram82_left.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132b7818271b72164b0b283b342b142b04260428132b2818271b241b04164b07420b354b142b04260428132b271827142514051b24153214321502164b071203210))).map Grid.toRows)
private def box23973_15_gram83_run0 : Option (Grid 12) := box23973_15_gram83_run0Rows.map Grid.ofRows
private theorem box23973_15_gram83_run0_eq : (box23973_15_gram82_left.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132b7818271b72164b0b283b342b142b04260428132b2818271b241b04164b07420b354b142b04260428132b271827142514051b24153214321502164b071203210)) = box23973_15_gram83_run0 := by decide +kernel

private def box23973_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram83_run0.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132))).map Grid.toRows)
private def box23973_15_gram83_run32 : Option (Grid 12) := box23973_15_gram83_run32Rows.map Grid.ofRows
private theorem box23973_15_gram83_run32_eq : (box23973_15_gram83_run0.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132)) = box23973_15_gram83_run32 := by decide +kernel

private def box23973_15_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram83_run32.bind (run row23973Orientation.signs 5 0x817686b476b476a46493))).map Grid.toRows)
private def box23973_15_gram83_run64 : Option (Grid 12) := box23973_15_gram83_run64Rows.map Grid.ofRows
private theorem box23973_15_gram83_run64_eq : (box23973_15_gram83_run32.bind (run row23973Orientation.signs 5 0x817686b476b476a46493)) = box23973_15_gram83_run64 := by decide +kernel

private theorem box23973_15_gram83_run : box23973_15_gram82_left.bind (run row23973Orientation.signs 69 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132b7818271b72164b0b283b342b142b04260428132b2818271b241b04164b07420b354b142b04260428132b271827142514051b24153214321502164b071203210) = box23973_15_gram83_run64 :=
  run_from_eq row23973Orientation.signs 32 37 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132b7818271b72164b0b283b342b142b04260428132b2818271b241b04164b07420b354b142b04260428132b271827142514051b24153214321502164b071203210 box23973_15_gram83_run0_eq (run_from_eq row23973Orientation.signs 32 5 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132 box23973_15_gram83_run32_eq (box23973_15_gram83_run64_eq))

def box23973_15_gram83 : Tree 12 := .close 69 0x817686b476b476a464938642634261427621a6b064b094a064a0a690a0b7619390436142b0426042843276b1b781b2718271b72164b091b094a0ba90b960a0b7ba74b142b04260428132b7818271b72164b0b283b342b142b04260428132b2818271b241b04164b07420b354b142b04260428132b271827142514051b24153214321502164b071203210
private theorem box23973_15_gram83_checked : box23973_15_gram83.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box23973_15_gram83_run (by decide +kernel)

private def box23973_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram82_right.bind (run row23973Orientation.signs 32 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354b283b142b04260428132b781b2718271b241b041b721432164b07420b354b342b142b04260428132b781b271827142514051b24153214321502164b071203210))).map Grid.toRows)
private def box23973_15_gram84_run0 : Option (Grid 12) := box23973_15_gram84_run0Rows.map Grid.ofRows
private theorem box23973_15_gram84_run0_eq : (box23973_15_gram82_right.bind (run row23973Orientation.signs 32 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354b283b142b04260428132b781b2718271b241b041b721432164b07420b354b342b142b04260428132b781b271827142514051b24153214321502164b071203210)) = box23973_15_gram84_run0 := by decide +kernel

private def box23973_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram84_run0.bind (run row23973Orientation.signs 32 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354))).map Grid.toRows)
private def box23973_15_gram84_run32 : Option (Grid 12) := box23973_15_gram84_run32Rows.map Grid.ofRows
private theorem box23973_15_gram84_run32_eq : (box23973_15_gram84_run0.bind (run row23973Orientation.signs 32 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354)) = box23973_15_gram84_run32 := by decide +kernel

private def box23973_15_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram84_run32.bind (run row23973Orientation.signs 4 0xb2646493b283b342))).map Grid.toRows)
private def box23973_15_gram84_run64 : Option (Grid 12) := box23973_15_gram84_run64Rows.map Grid.ofRows
private theorem box23973_15_gram84_run64_eq : (box23973_15_gram84_run32.bind (run row23973Orientation.signs 4 0xb2646493b283b342)) = box23973_15_gram84_run64 := by decide +kernel

private theorem box23973_15_gram84_run : box23973_15_gram82_right.bind (run row23973Orientation.signs 68 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354b283b142b04260428132b781b2718271b241b041b721432164b07420b354b342b142b04260428132b781b271827142514051b24153214321502164b071203210) = box23973_15_gram84_run64 :=
  run_from_eq row23973Orientation.signs 32 36 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354b283b142b04260428132b781b2718271b241b041b721432164b07420b354b342b142b04260428132b781b271827142514051b24153214321502164b071203210 box23973_15_gram84_run0_eq (run_from_eq row23973Orientation.signs 32 4 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354 box23973_15_gram84_run32_eq (box23973_15_gram84_run64_eq))

def box23973_15_gram84 : Tree 12 := .close 68 0xb2646493b283b34263428271b321432164b094a064a0a690a0b7b296a096ba74b28392439043b342b04260428132b7818271b721a6b064b0b9a094a0ba90b9603240a0b7ba74b354b283b142b04260428132b781b2718271b241b041b721432164b07420b354b342b142b04260428132b781b271827142514051b24153214321502164b071203210
private theorem box23973_15_gram84_checked : box23973_15_gram84.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box23973_15_gram84_run (by decide +kernel)

def box23973_15_gram82 : Tree 12 := .split 16 0xb154b042b781b571b271b1548132b781b57182718132b7818271813282717120 1 2 (90633774629734) box23973_15_gram83 box23973_15_gram84
private theorem box23973_15_gram82_checked : box23973_15_gram82.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box23973_15_gram82_run box23973_15_gram82_left_eq box23973_15_gram82_right_eq box23973_15_gram83_checked box23973_15_gram84_checked

private def box23973_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram81_right.bind (run row23973Orientation.signs 32 0xb154b04260428132b781b571b271827164b0b154b0426042b781b571b27164b0b154b0428132b781b571b2718271b1548132b781b57182718132b78182717120))).map Grid.toRows)
private def box23973_15_gram85_run0 : Option (Grid 12) := box23973_15_gram85_run0Rows.map Grid.ofRows
private theorem box23973_15_gram85_run0_eq : (box23973_15_gram81_right.bind (run row23973Orientation.signs 32 0xb154b04260428132b781b571b271827164b0b154b0426042b781b571b27164b0b154b0428132b781b571b2718271b1548132b781b57182718132b78182717120)) = box23973_15_gram85_run0 := by decide +kernel

private theorem box23973_15_gram85_run : box23973_15_gram81_right.bind (run row23973Orientation.signs 32 0xb154b04260428132b781b571b271827164b0b154b0426042b781b571b27164b0b154b0428132b781b571b2718271b1548132b781b57182718132b78182717120) = box23973_15_gram85_run0 :=
  box23973_15_gram85_run0_eq

private def box23973_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram85_run0 0 0 1 2 (90633774629734) false).map Grid.toRows)
private def box23973_15_gram85_left : Option (Grid 12) := box23973_15_gram85_leftRows.map Grid.ofRows
private theorem box23973_15_gram85_left_eq : splitChild? row23973Orientation.signs box23973_15_gram85_run0 0 0 1 2 (90633774629734) false = box23973_15_gram85_left := by decide +kernel

private def box23973_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_15_gram85_run0 0 0 1 2 (90633774629734) true).map Grid.toRows)
private def box23973_15_gram85_right : Option (Grid 12) := box23973_15_gram85_rightRows.map Grid.ofRows
private theorem box23973_15_gram85_right_eq : splitChild? row23973Orientation.signs box23973_15_gram85_run0 0 0 1 2 (90633774629734) true = box23973_15_gram85_right := by decide +kernel

private def box23973_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram85_left.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342b142b04260428132b781b2818271b241b041b72194b064b0b960742085b4b354b142b042604284328132b271827142514051b24153214321502164b071203210))).map Grid.toRows)
private def box23973_15_gram86_run0 : Option (Grid 12) := box23973_15_gram86_run0Rows.map Grid.ofRows
private theorem box23973_15_gram86_run0_eq : (box23973_15_gram85_left.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342b142b04260428132b781b2818271b241b041b72194b064b0b960742085b4b354b142b042604284328132b271827142514051b24153214321502164b071203210)) = box23973_15_gram86_run0 := by decide +kernel

private def box23973_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram86_run0.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342))).map Grid.toRows)
private def box23973_15_gram86_run32 : Option (Grid 12) := box23973_15_gram86_run32Rows.map Grid.ofRows
private theorem box23973_15_gram86_run32_eq : (box23973_15_gram86_run0.bind (run row23973Orientation.signs 32 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342)) = box23973_15_gram86_run32 := by decide +kernel

private def box23973_15_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram86_run32.bind (run row23973Orientation.signs 27 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621))).map Grid.toRows)
private def box23973_15_gram86_run64 : Option (Grid 12) := box23973_15_gram86_run64Rows.map Grid.ofRows
private theorem box23973_15_gram86_run64_eq : (box23973_15_gram86_run32.bind (run row23973Orientation.signs 27 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621)) = box23973_15_gram86_run64 := by decide +kernel

private theorem box23973_15_gram86_run : box23973_15_gram85_left.bind (run row23973Orientation.signs 91 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342b142b04260428132b781b2818271b241b041b72194b064b0b960742085b4b354b142b042604284328132b271827142514051b24153214321502164b071203210) = box23973_15_gram86_run64 :=
  run_from_eq row23973Orientation.signs 32 59 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342b142b04260428132b781b2818271b241b041b72194b064b0b960742085b4b354b142b042604284328132b271827142514051b24153214321502164b071203210 box23973_15_gram86_run0_eq (run_from_eq row23973Orientation.signs 32 27 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342 box23973_15_gram86_run32_eq (box23973_15_gram86_run64_eq))

def box23973_15_gram86 : Tree 12 := .close 91 0x817686b476b476a464938642634261428432813264b094a064a0a690a640a0b7a096ba7482539043b0426042b781b2718271b7217621a6b064b094a0ba90b960a0b785b4ba746193b28391439043b3426342b142b042604284328132b7818271b72194b064b0ba90b960a0b7ba74b28382539043b342b142b04260428132b781b2818271b241b041b72194b064b0b960742085b4b354b142b042604284328132b271827142514051b24153214321502164b071203210
private theorem box23973_15_gram86_checked : box23973_15_gram86.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box23973_15_gram86_run (by decide +kernel)

private def box23973_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram85_right.bind (run row23973Orientation.signs 32 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7ba74b283b142b0426042b781b2718271b241b041b721432164b07420b354b054b142b04260428132b781b571b271827142514051b24153214321502171203210))).map Grid.toRows)
private def box23973_15_gram87_run0 : Option (Grid 12) := box23973_15_gram87_run0Rows.map Grid.ofRows
private theorem box23973_15_gram87_run0_eq : (box23973_15_gram85_right.bind (run row23973Orientation.signs 32 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7ba74b283b142b0426042b781b2718271b241b041b721432164b07420b354b054b142b04260428132b781b571b271827142514051b24153214321502171203210)) = box23973_15_gram87_run0 := by decide +kernel

private def box23973_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_15_gram87_run0.bind (run row23973Orientation.signs 30 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7))).map Grid.toRows)
private def box23973_15_gram87_run32 : Option (Grid 12) := box23973_15_gram87_run32Rows.map Grid.ofRows
private theorem box23973_15_gram87_run32_eq : (box23973_15_gram87_run0.bind (run row23973Orientation.signs 30 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7)) = box23973_15_gram87_run32 := by decide +kernel

private theorem box23973_15_gram87_run : box23973_15_gram85_right.bind (run row23973Orientation.signs 62 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7ba74b283b142b0426042b781b2718271b241b041b721432164b07420b354b054b142b04260428132b781b571b271827142514051b24153214321502171203210) = box23973_15_gram87_run32 :=
  run_from_eq row23973Orientation.signs 32 30 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7ba74b283b142b0426042b781b2718271b241b041b721432164b07420b354b054b142b04260428132b781b571b271827142514051b24153214321502171203210 box23973_15_gram87_run0_eq (box23973_15_gram87_run32_eq)

def box23973_15_gram87 : Tree 12 := .close 62 0x90646493904394626342604264b094a064a0a690a0b792b6ba74b28392439043b342b0426042b781b721b321432164b0b9a094a0ba90b9603240a0b7ba74b283b142b0426042b781b2718271b241b041b721432164b07420b354b054b142b04260428132b781b571b271827142514051b24153214321502171203210
private theorem box23973_15_gram87_checked : box23973_15_gram87.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box23973_15_gram87_run (by decide +kernel)

def box23973_15_gram85 : Tree 12 := .split 32 0xb154b04260428132b781b571b271827164b0b154b0426042b781b571b27164b0b154b0428132b781b571b2718271b1548132b781b57182718132b78182717120 1 2 (90633774629734) box23973_15_gram86 box23973_15_gram87
private theorem box23973_15_gram85_checked : box23973_15_gram85.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box23973_15_gram85_run box23973_15_gram85_left_eq box23973_15_gram85_right_eq box23973_15_gram86_checked box23973_15_gram87_checked

def box23973_15_gram81 : Tree 12 := .split 4 0x4251405150213210 0 7 (203445842593809) box23973_15_gram82 box23973_15_gram85
theorem box23973_15_gram81_checked : box23973_15_gram81.checkToFrom row23973Orientation.signs (fun _ => false) box23973_15_gram80_left = true :=
  Tree.checkToFrom_split_eq box23973_15_gram81_run box23973_15_gram81_left_eq box23973_15_gram81_right_eq box23973_15_gram82_checked box23973_15_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
