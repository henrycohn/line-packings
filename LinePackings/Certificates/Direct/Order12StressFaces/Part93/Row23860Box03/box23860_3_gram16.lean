module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box03.Bounds

/-! # Gram checks for row 23860 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram0_right.bind (run row23860Orientation.signs 11 0x50212130321073852153753221303210738521533210))).map Grid.toRows)
private def box23860_3_gram16_run0 : Option (Grid 12) := box23860_3_gram16_run0Rows.map Grid.ofRows
private theorem box23860_3_gram16_run0_eq : (box23860_3_gram0_right.bind (run row23860Orientation.signs 11 0x50212130321073852153753221303210738521533210)) = box23860_3_gram16_run0 := by decide +kernel

private theorem box23860_3_gram16_run : box23860_3_gram0_right.bind (run row23860Orientation.signs 11 0x50212130321073852153753221303210738521533210) = box23860_3_gram16_run0 :=
  box23860_3_gram16_run0_eq

private def box23860_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram16_run0 0 0 1 11 (157199288622896) false).map Grid.toRows)
private def box23860_3_gram16_left : Option (Grid 12) := box23860_3_gram16_leftRows.map Grid.ofRows
private theorem box23860_3_gram16_left_eq : splitChild? row23860Orientation.signs box23860_3_gram16_run0 0 0 1 11 (157199288622896) false = box23860_3_gram16_left := by decide +kernel

private def box23860_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram16_run0 0 0 1 11 (157199288622896) true).map Grid.toRows)
private def box23860_3_gram16_right : Option (Grid 12) := box23860_3_gram16_rightRows.map Grid.ofRows
private theorem box23860_3_gram16_right_eq : splitChild? row23860Orientation.signs box23860_3_gram16_run0 0 0 1 11 (157199288622896) true = box23860_3_gram16_right := by decide +kernel

private def box23860_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram16_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_3_gram17_run0 : Option (Grid 12) := box23860_3_gram17_run0Rows.map Grid.ofRows
private theorem box23860_3_gram17_run0_eq : (box23860_3_gram16_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_3_gram17_run0 := by decide +kernel

private theorem box23860_3_gram17_run : box23860_3_gram16_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_3_gram17_run0 :=
  box23860_3_gram17_run0_eq

private def box23860_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram17_run0 0 0 0 5 (163146054682586) false).map Grid.toRows)
private def box23860_3_gram17_left : Option (Grid 12) := box23860_3_gram17_leftRows.map Grid.ofRows
private theorem box23860_3_gram17_left_eq : splitChild? row23860Orientation.signs box23860_3_gram17_run0 0 0 0 5 (163146054682586) false = box23860_3_gram17_left := by decide +kernel

private def box23860_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram17_run0 0 0 0 5 (163146054682586) true).map Grid.toRows)
private def box23860_3_gram17_right : Option (Grid 12) := box23860_3_gram17_rightRows.map Grid.ofRows
private theorem box23860_3_gram17_right_eq : splitChild? row23860Orientation.signs box23860_3_gram17_run0 0 0 0 5 (163146054682586) true = box23860_3_gram17_right := by decide +kernel

private def box23860_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram17_left.bind (run row23860Orientation.signs 29 0x74a994a797a4975374539562753292314321946092604260916021506540213053104310321061b5738560527532405150215460215065405310))).map Grid.toRows)
private def box23860_3_gram18_run0 : Option (Grid 12) := box23860_3_gram18_run0Rows.map Grid.ofRows
private theorem box23860_3_gram18_run0_eq : (box23860_3_gram17_left.bind (run row23860Orientation.signs 29 0x74a994a797a4975374539562753292314321946092604260916021506540213053104310321061b5738560527532405150215460215065405310)) = box23860_3_gram18_run0 := by decide +kernel

private theorem box23860_3_gram18_run : box23860_3_gram17_left.bind (run row23860Orientation.signs 29 0x74a994a797a4975374539562753292314321946092604260916021506540213053104310321061b5738560527532405150215460215065405310) = box23860_3_gram18_run0 :=
  box23860_3_gram18_run0_eq

def box23860_3_gram18 : Tree 12 := .close 29 0x74a994a797a4975374539562753292314321946092604260916021506540213053104310321061b5738560527532405150215460215065405310
private theorem box23860_3_gram18_checked : box23860_3_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_3_gram18_run (by decide +kernel)

private def box23860_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram17_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_3_gram19_run0 : Option (Grid 12) := box23860_3_gram19_run0Rows.map Grid.ofRows
private theorem box23860_3_gram19_run0_eq : (box23860_3_gram17_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_3_gram19_run0 := by decide +kernel

private theorem box23860_3_gram19_run : box23860_3_gram17_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_3_gram19_run0 :=
  box23860_3_gram19_run0_eq

private def box23860_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram19_run0 0 0 1 11 (133535555458154) false).map Grid.toRows)
private def box23860_3_gram19_left : Option (Grid 12) := box23860_3_gram19_leftRows.map Grid.ofRows
private theorem box23860_3_gram19_left_eq : splitChild? row23860Orientation.signs box23860_3_gram19_run0 0 0 1 11 (133535555458154) false = box23860_3_gram19_left := by decide +kernel

private def box23860_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram19_run0 0 0 1 11 (133535555458154) true).map Grid.toRows)
private def box23860_3_gram19_right : Option (Grid 12) := box23860_3_gram19_rightRows.map Grid.ofRows
private theorem box23860_3_gram19_right_eq : splitChild? row23860Orientation.signs box23860_3_gram19_run0 0 0 1 11 (133535555458154) true = box23860_3_gram19_right := by decide +kernel

private def box23860_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram19_left.bind (run row23860Orientation.signs 8 0x426061b57385425140516540753254b1))).map Grid.toRows)
private def box23860_3_gram20_run0 : Option (Grid 12) := box23860_3_gram20_run0Rows.map Grid.ofRows
private theorem box23860_3_gram20_run0_eq : (box23860_3_gram19_left.bind (run row23860Orientation.signs 8 0x426061b57385425140516540753254b1)) = box23860_3_gram20_run0 := by decide +kernel

private theorem box23860_3_gram20_run : box23860_3_gram19_left.bind (run row23860Orientation.signs 8 0x426061b57385425140516540753254b1) = box23860_3_gram20_run0 :=
  box23860_3_gram20_run0_eq

private def box23860_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram20_run0 0 0 0 5 (183836404817482) false).map Grid.toRows)
private def box23860_3_gram20_left : Option (Grid 12) := box23860_3_gram20_leftRows.map Grid.ofRows
private theorem box23860_3_gram20_left_eq : splitChild? row23860Orientation.signs box23860_3_gram20_run0 0 0 0 5 (183836404817482) false = box23860_3_gram20_left := by decide +kernel

private def box23860_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram20_run0 0 0 0 5 (183836404817482) true).map Grid.toRows)
private def box23860_3_gram20_right : Option (Grid 12) := box23860_3_gram20_rightRows.map Grid.ofRows
private theorem box23860_3_gram20_right_eq : splitChild? row23860Orientation.signs box23860_3_gram20_run0 0 0 0 5 (183836404817482) true = box23860_3_gram20_right := by decide +kernel

private def box23860_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram20_left.bind (run row23860Orientation.signs 32 0x94a797a49753753294609540742074a994a7738597a497539562753294b064b092b0b9609460426042506540742032107385b253705360527532b261b351b251b0514051425021505310))).map Grid.toRows)
private def box23860_3_gram21_run0 : Option (Grid 12) := box23860_3_gram21_run0Rows.map Grid.ofRows
private theorem box23860_3_gram21_run0_eq : (box23860_3_gram20_left.bind (run row23860Orientation.signs 32 0x94a797a49753753294609540742074a994a7738597a497539562753294b064b092b0b9609460426042506540742032107385b253705360527532b261b351b251b0514051425021505310)) = box23860_3_gram21_run0 := by decide +kernel

private def box23860_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram21_run0.bind (run row23860Orientation.signs 5 0x94a797a4975375329460))).map Grid.toRows)
private def box23860_3_gram21_run32 : Option (Grid 12) := box23860_3_gram21_run32Rows.map Grid.ofRows
private theorem box23860_3_gram21_run32_eq : (box23860_3_gram21_run0.bind (run row23860Orientation.signs 5 0x94a797a4975375329460)) = box23860_3_gram21_run32 := by decide +kernel

private theorem box23860_3_gram21_run : box23860_3_gram20_left.bind (run row23860Orientation.signs 37 0x94a797a49753753294609540742074a994a7738597a497539562753294b064b092b0b9609460426042506540742032107385b253705360527532b261b351b251b0514051425021505310) = box23860_3_gram21_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x94a797a49753753294609540742074a994a7738597a497539562753294b064b092b0b9609460426042506540742032107385b253705360527532b261b351b251b0514051425021505310 box23860_3_gram21_run0_eq (box23860_3_gram21_run32_eq)

def box23860_3_gram21 : Tree 12 := .close 37 0x94a797a49753753294609540742074a994a7738597a497539562753294b064b092b0b9609460426042506540742032107385b253705360527532b261b351b251b0514051425021505310
private theorem box23860_3_gram21_checked : box23860_3_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_3_gram21_run (by decide +kernel)

private def box23860_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram20_right.bind (run row23860Orientation.signs 23 0x7385956275327385753292b03210738521537532b26194b0b9603210b2532153b3514351b251b051215095305310))).map Grid.toRows)
private def box23860_3_gram22_run0 : Option (Grid 12) := box23860_3_gram22_run0Rows.map Grid.ofRows
private theorem box23860_3_gram22_run0_eq : (box23860_3_gram20_right.bind (run row23860Orientation.signs 23 0x7385956275327385753292b03210738521537532b26194b0b9603210b2532153b3514351b251b051215095305310)) = box23860_3_gram22_run0 := by decide +kernel

private theorem box23860_3_gram22_run : box23860_3_gram20_right.bind (run row23860Orientation.signs 23 0x7385956275327385753292b03210738521537532b26194b0b9603210b2532153b3514351b251b051215095305310) = box23860_3_gram22_run0 :=
  box23860_3_gram22_run0_eq

private def box23860_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram22_run0 0 0 1 11 (121703688875783) false).map Grid.toRows)
private def box23860_3_gram22_left : Option (Grid 12) := box23860_3_gram22_leftRows.map Grid.ofRows
private theorem box23860_3_gram22_left_eq : splitChild? row23860Orientation.signs box23860_3_gram22_run0 0 0 1 11 (121703688875783) false = box23860_3_gram22_left := by decide +kernel

private def box23860_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_3_gram22_run0 0 0 1 11 (121703688875783) true).map Grid.toRows)
private def box23860_3_gram22_right : Option (Grid 12) := box23860_3_gram22_rightRows.map Grid.ofRows
private theorem box23860_3_gram22_right_eq : splitChild? row23860Orientation.signs box23860_3_gram22_run0 0 0 1 11 (121703688875783) true = box23860_3_gram22_right := by decide +kernel

private def box23860_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram22_left.bind (run row23860Orientation.signs 28 0x75434372734274a994a7738597a497537453425395627532435194b092b0b960954094a7738597a497537453b253753254b1b261b351b051))).map Grid.toRows)
private def box23860_3_gram23_run0 : Option (Grid 12) := box23860_3_gram23_run0Rows.map Grid.ofRows
private theorem box23860_3_gram23_run0_eq : (box23860_3_gram22_left.bind (run row23860Orientation.signs 28 0x75434372734274a994a7738597a497537453425395627532435194b092b0b960954094a7738597a497537453b253753254b1b261b351b051)) = box23860_3_gram23_run0 := by decide +kernel

private theorem box23860_3_gram23_run : box23860_3_gram22_left.bind (run row23860Orientation.signs 28 0x75434372734274a994a7738597a497537453425395627532435194b092b0b960954094a7738597a497537453b253753254b1b261b351b051) = box23860_3_gram23_run0 :=
  box23860_3_gram23_run0_eq

def box23860_3_gram23 : Tree 12 := .close 28 0x75434372734274a994a7738597a497537453425395627532435194b092b0b960954094a7738597a497537453b253753254b1b261b351b051
private theorem box23860_3_gram23_checked : box23860_3_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_3_gram23_run (by decide +kernel)

private def box23860_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram22_right.bind (run row23860Orientation.signs 19 0x94a797a49753745395439562435194b092b0b96074a994a797a497537453b25354b1b351b051))).map Grid.toRows)
private def box23860_3_gram24_run0 : Option (Grid 12) := box23860_3_gram24_run0Rows.map Grid.ofRows
private theorem box23860_3_gram24_run0_eq : (box23860_3_gram22_right.bind (run row23860Orientation.signs 19 0x94a797a49753745395439562435194b092b0b96074a994a797a497537453b25354b1b351b051)) = box23860_3_gram24_run0 := by decide +kernel

private theorem box23860_3_gram24_run : box23860_3_gram22_right.bind (run row23860Orientation.signs 19 0x94a797a49753745395439562435194b092b0b96074a994a797a497537453b25354b1b351b051) = box23860_3_gram24_run0 :=
  box23860_3_gram24_run0_eq

def box23860_3_gram24 : Tree 12 := .close 19 0x94a797a49753745395439562435194b092b0b96074a994a797a497537453b25354b1b351b051
private theorem box23860_3_gram24_checked : box23860_3_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_3_gram24_run (by decide +kernel)

def box23860_3_gram22 : Tree 12 := .split 23 0x7385956275327385753292b03210738521537532b26194b0b9603210b2532153b3514351b251b051215095305310 1 11 (121703688875783) box23860_3_gram23 box23860_3_gram24
private theorem box23860_3_gram22_checked : box23860_3_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box23860_3_gram22_run box23860_3_gram22_left_eq box23860_3_gram22_right_eq box23860_3_gram23_checked box23860_3_gram24_checked

def box23860_3_gram20 : Tree 12 := .split 8 0x426061b57385425140516540753254b1 0 5 (183836404817482) box23860_3_gram21 box23860_3_gram22
private theorem box23860_3_gram20_checked : box23860_3_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_3_gram20_run box23860_3_gram20_left_eq box23860_3_gram20_right_eq box23860_3_gram21_checked box23860_3_gram22_checked

private def box23860_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram19_right.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b57385215365b27532b2614351405161b0b960321061b5b25365b254b1b351b251b051))).map Grid.toRows)
private def box23860_3_gram25_run0 : Option (Grid 12) := box23860_3_gram25_run0Rows.map Grid.ofRows
private theorem box23860_3_gram25_run0_eq : (box23860_3_gram19_right.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b57385215365b27532b2614351405161b0b960321061b5b25365b254b1b351b251b051)) = box23860_3_gram25_run0 := by decide +kernel

private def box23860_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram25_run0.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b321))).map Grid.toRows)
private def box23860_3_gram25_run32 : Option (Grid 12) := box23860_3_gram25_run32Rows.map Grid.ofRows
private theorem box23860_3_gram25_run32_eq : (box23860_3_gram25_run0.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b321)) = box23860_3_gram25_run32 := by decide +kernel

private def box23860_3_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram25_run32.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253))).map Grid.toRows)
private def box23860_3_gram25_run64 : Option (Grid 12) := box23860_3_gram25_run64Rows.map Grid.ofRows
private theorem box23860_3_gram25_run64_eq : (box23860_3_gram25_run32.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253)) = box23860_3_gram25_run64 := by decide +kernel

private def box23860_3_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram25_run64.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540))).map Grid.toRows)
private def box23860_3_gram25_run96 : Option (Grid 12) := box23860_3_gram25_run96Rows.map Grid.ofRows
private theorem box23860_3_gram25_run96_eq : (box23860_3_gram25_run64.bind (run row23860Orientation.signs 32 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540)) = box23860_3_gram25_run96 := by decide +kernel

private def box23860_3_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram25_run96.bind (run row23860Orientation.signs 18 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b4))).map Grid.toRows)
private def box23860_3_gram25_run128 : Option (Grid 12) := box23860_3_gram25_run128Rows.map Grid.ofRows
private theorem box23860_3_gram25_run128_eq : (box23860_3_gram25_run96.bind (run row23860Orientation.signs 18 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b4)) = box23860_3_gram25_run128 := by decide +kernel

private theorem box23860_3_gram25_run : box23860_3_gram19_right.bind (run row23860Orientation.signs 146 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b57385215365b27532b2614351405161b0b960321061b5b25365b254b1b351b251b051) = box23860_3_gram25_run128 :=
  run_from_eq row23860Orientation.signs 32 114 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b57385215365b27532b2614351405161b0b960321061b5b25365b254b1b351b251b051 box23860_3_gram25_run0_eq (run_from_eq row23860Orientation.signs 32 82 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b321 box23860_3_gram25_run32_eq (run_from_eq row23860Orientation.signs 32 50 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253 box23860_3_gram25_run64_eq (run_from_eq row23860Orientation.signs 32 18 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540 box23860_3_gram25_run96_eq (box23860_3_gram25_run128_eq))))

def box23860_3_gram25 : Tree 12 := .close 146 0x754174a994a771b497a49753745375327132b7619460321074a994a761b521b5738571b497a495b397537453215365b29562b73275327132b26164b092b061b0b96094609540321074a994a797a497537453b2532153b061b321432164b0946042609540321094a761b521b5738571b497a497537453b25365b29562b35260527532b261b061b321432194b064b092b061b0b960946042609540321061b521b57385b253215365b29562b35260527532b261b061b32194b064b092b0321061b521b57385b253215365b27532b261b061b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b57385215365b27532b2614351405161b0b960321061b5b25365b254b1b351b251b051
private theorem box23860_3_gram25_checked : box23860_3_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_3_gram25_run (by decide +kernel)

def box23860_3_gram19 : Tree 12 := .split 1 0x5310 1 11 (133535555458154) box23860_3_gram20 box23860_3_gram25
private theorem box23860_3_gram19_checked : box23860_3_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box23860_3_gram19_run box23860_3_gram19_left_eq box23860_3_gram19_right_eq box23860_3_gram20_checked box23860_3_gram25_checked

def box23860_3_gram17 : Tree 12 := .split 1 0x54b1 0 5 (163146054682586) box23860_3_gram18 box23860_3_gram19
private theorem box23860_3_gram17_checked : box23860_3_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_3_gram17_run box23860_3_gram17_left_eq box23860_3_gram17_right_eq box23860_3_gram18_checked box23860_3_gram19_checked

private def box23860_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_3_gram16_right.bind (run row23860Orientation.signs 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_3_gram26_run0 : Option (Grid 12) := box23860_3_gram26_run0Rows.map Grid.ofRows
private theorem box23860_3_gram26_run0_eq : (box23860_3_gram16_right.bind (run row23860Orientation.signs 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051)) = box23860_3_gram26_run0 := by decide +kernel

private theorem box23860_3_gram26_run : box23860_3_gram16_right.bind (run row23860Orientation.signs 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051) = box23860_3_gram26_run0 :=
  box23860_3_gram26_run0_eq

def box23860_3_gram26 : Tree 12 := .close 16 0xb21021b5b26565b2b062b253b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_3_gram26_checked : box23860_3_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box23860_3_gram26_run (by decide +kernel)

def box23860_3_gram16 : Tree 12 := .split 11 0x50212130321073852153753221303210738521533210 1 11 (157199288622896) box23860_3_gram17 box23860_3_gram26
theorem box23860_3_gram16_checked : box23860_3_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_3_gram16_run box23860_3_gram16_left_eq box23860_3_gram16_right_eq box23860_3_gram17_checked box23860_3_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
