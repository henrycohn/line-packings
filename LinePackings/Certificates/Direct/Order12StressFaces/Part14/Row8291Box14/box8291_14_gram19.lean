module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds

/-! # Gram checks for row 8291 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_14_gram19_run : box8291_14_gram18_left.bind (run row8291Orientation.signs 0 0x0) = box8291_14_gram18_left :=
  run_from_zero row8291Orientation.signs 0 box8291_14_gram18_left

private def box8291_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram18_left 0 0 0 6 (158531125408841) false).map Grid.toRows)
private def box8291_14_gram19_left : Option (Grid 12) := box8291_14_gram19_leftRows.map Grid.ofRows
private theorem box8291_14_gram19_left_eq : splitChild? row8291Orientation.signs box8291_14_gram18_left 0 0 0 6 (158531125408841) false = box8291_14_gram19_left := by decide +kernel

private def box8291_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram18_left 0 0 0 6 (158531125408841) true).map Grid.toRows)
private def box8291_14_gram19_right : Option (Grid 12) := box8291_14_gram19_rightRows.map Grid.ofRows
private theorem box8291_14_gram19_right_eq : splitChild? row8291Orientation.signs box8291_14_gram18_left 0 0 0 6 (158531125408841) true = box8291_14_gram19_right := by decide +kernel

private theorem box8291_14_gram20_run : box8291_14_gram19_left.bind (run row8291Orientation.signs 0 0x0) = box8291_14_gram19_left :=
  run_from_zero row8291Orientation.signs 0 box8291_14_gram19_left

private def box8291_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram19_left 0 0 0 4 (53512486405614) false).map Grid.toRows)
private def box8291_14_gram20_left : Option (Grid 12) := box8291_14_gram20_leftRows.map Grid.ofRows
private theorem box8291_14_gram20_left_eq : splitChild? row8291Orientation.signs box8291_14_gram19_left 0 0 0 4 (53512486405614) false = box8291_14_gram20_left := by decide +kernel

private def box8291_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram19_left 0 0 0 4 (53512486405614) true).map Grid.toRows)
private def box8291_14_gram20_right : Option (Grid 12) := box8291_14_gram20_rightRows.map Grid.ofRows
private theorem box8291_14_gram20_right_eq : splitChild? row8291Orientation.signs box8291_14_gram19_left 0 0 0 4 (53512486405614) true = box8291_14_gram20_right := by decide +kernel

private def box8291_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram20_left.bind (run row8291Orientation.signs 3 0x703171439041))).map Grid.toRows)
private def box8291_14_gram21_run0 : Option (Grid 12) := box8291_14_gram21_run0Rows.map Grid.ofRows
private theorem box8291_14_gram21_run0_eq : (box8291_14_gram20_left.bind (run row8291Orientation.signs 3 0x703171439041)) = box8291_14_gram21_run0 := by decide +kernel

private theorem box8291_14_gram21_run : box8291_14_gram20_left.bind (run row8291Orientation.signs 3 0x703171439041) = box8291_14_gram21_run0 :=
  box8291_14_gram21_run0_eq

private def box8291_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram21_run0 0 0 0 6 (136905664883819) false).map Grid.toRows)
private def box8291_14_gram21_left : Option (Grid 12) := box8291_14_gram21_leftRows.map Grid.ofRows
private theorem box8291_14_gram21_left_eq : splitChild? row8291Orientation.signs box8291_14_gram21_run0 0 0 0 6 (136905664883819) false = box8291_14_gram21_left := by decide +kernel

private def box8291_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram21_run0 0 0 0 6 (136905664883819) true).map Grid.toRows)
private def box8291_14_gram21_right : Option (Grid 12) := box8291_14_gram21_rightRows.map Grid.ofRows
private theorem box8291_14_gram21_right_eq : splitChild? row8291Orientation.signs box8291_14_gram21_run0 0 0 0 6 (136905664883819) true = box8291_14_gram21_right := by decide +kernel

private def box8291_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram21_left.bind (run row8291Orientation.signs 4 0x80a6a064a0969064))).map Grid.toRows)
private def box8291_14_gram22_run0 : Option (Grid 12) := box8291_14_gram22_run0Rows.map Grid.ofRows
private theorem box8291_14_gram22_run0_eq : (box8291_14_gram21_left.bind (run row8291Orientation.signs 4 0x80a6a064a0969064)) = box8291_14_gram22_run0 := by decide +kernel

private theorem box8291_14_gram22_run : box8291_14_gram21_left.bind (run row8291Orientation.signs 4 0x80a6a064a0969064) = box8291_14_gram22_run0 :=
  box8291_14_gram22_run0_eq

private def box8291_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram22_run0 0 0 0 4 (41145424332162) false).map Grid.toRows)
private def box8291_14_gram22_left : Option (Grid 12) := box8291_14_gram22_leftRows.map Grid.ofRows
private theorem box8291_14_gram22_left_eq : splitChild? row8291Orientation.signs box8291_14_gram22_run0 0 0 0 4 (41145424332162) false = box8291_14_gram22_left := by decide +kernel

private def box8291_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram22_run0 0 0 0 4 (41145424332162) true).map Grid.toRows)
private def box8291_14_gram22_right : Option (Grid 12) := box8291_14_gram22_rightRows.map Grid.ofRows
private theorem box8291_14_gram22_right_eq : splitChild? row8291Orientation.signs box8291_14_gram22_run0 0 0 0 4 (41145424332162) true = box8291_14_gram22_right := by decide +kernel

private def box8291_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram22_left.bind (run row8291Orientation.signs 32 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370a7607640b24087a9b487b08780a6a0766374a7647064b0737043a740764074b887a976a9a74063207698b09880a67096a28690a4a06470434260a34082404310))).map Grid.toRows)
private def box8291_14_gram23_run0 : Option (Grid 12) := box8291_14_gram23_run0Rows.map Grid.ofRows
private theorem box8291_14_gram23_run0_eq : (box8291_14_gram22_left.bind (run row8291Orientation.signs 32 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370a7607640b24087a9b487b08780a6a0766374a7647064b0737043a740764074b887a976a9a74063207698b09880a67096a28690a4a06470434260a34082404310)) = box8291_14_gram23_run0 := by decide +kernel

private def box8291_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram23_run0.bind (run row8291Orientation.signs 32 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370))).map Grid.toRows)
private def box8291_14_gram23_run32 : Option (Grid 12) := box8291_14_gram23_run32Rows.map Grid.ofRows
private theorem box8291_14_gram23_run32_eq : (box8291_14_gram23_run0.bind (run row8291Orientation.signs 32 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370)) = box8291_14_gram23_run32 := by decide +kernel

private def box8291_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram23_run32.bind (run row8291Orientation.signs 6 0x32b7b38783a672a6a796a376))).map Grid.toRows)
private def box8291_14_gram23_run64 : Option (Grid 12) := box8291_14_gram23_run64Rows.map Grid.ofRows
private theorem box8291_14_gram23_run64_eq : (box8291_14_gram23_run32.bind (run row8291Orientation.signs 6 0x32b7b38783a672a6a796a376)) = box8291_14_gram23_run64 := by decide +kernel

private theorem box8291_14_gram23_run : box8291_14_gram22_left.bind (run row8291Orientation.signs 70 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370a7607640b24087a9b487b08780a6a0766374a7647064b0737043a740764074b887a976a9a74063207698b09880a67096a28690a4a06470434260a34082404310) = box8291_14_gram23_run64 :=
  run_from_eq row8291Orientation.signs 32 38 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370a7607640b24087a9b487b08780a6a0766374a7647064b0737043a740764074b887a976a9a74063207698b09880a67096a28690a4a06470434260a34082404310 box8291_14_gram23_run0_eq (run_from_eq row8291Orientation.signs 32 6 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370 box8291_14_gram23_run32_eq (box8291_14_gram23_run64_eq))

def box8291_14_gram23 : Tree 12 := .close 70 0x32b7b38783a672a6a796a376a2b5b2a5a79463748764a263b342b4807640a3406340b24072403240723074a974b8b487b08780a6ba86a376a07672b5b2a56374b042ba80b680b48063704370a7607640b24087a9b487b08780a6a0766374a7647064b0737043a740764074b887a976a9a74063207698b09880a67096a28690a4a06470434260a34082404310
private theorem box8291_14_gram23_checked : box8291_14_gram23.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram23_run (by decide +kernel)

private def box8291_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram22_right.bind (run row8291Orientation.signs 27 0x50a885b780a6a0766074a764704387407640754076a974a974b876a854a250a2a7808740a2868294704350429261a041804121404310))).map Grid.toRows)
private def box8291_14_gram24_run0 : Option (Grid 12) := box8291_14_gram24_run0Rows.map Grid.ofRows
private theorem box8291_14_gram24_run0_eq : (box8291_14_gram22_right.bind (run row8291Orientation.signs 27 0x50a885b780a6a0766074a764704387407640754076a974a974b876a854a250a2a7808740a2868294704350429261a041804121404310)) = box8291_14_gram24_run0 := by decide +kernel

private theorem box8291_14_gram24_run : box8291_14_gram22_right.bind (run row8291Orientation.signs 27 0x50a885b780a6a0766074a764704387407640754076a974a974b876a854a250a2a7808740a2868294704350429261a041804121404310) = box8291_14_gram24_run0 :=
  box8291_14_gram24_run0_eq

def box8291_14_gram24 : Tree 12 := .close 27 0x50a885b780a6a0766074a764704387407640754076a974a974b876a854a250a2a7808740a2868294704350429261a041804121404310
private theorem box8291_14_gram24_checked : box8291_14_gram24.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram24_run (by decide +kernel)

def box8291_14_gram22 : Tree 12 := .split 4 0x80a6a064a0969064 0 4 (41145424332162) box8291_14_gram23 box8291_14_gram24
private theorem box8291_14_gram22_checked : box8291_14_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram22_run box8291_14_gram22_left_eq box8291_14_gram22_right_eq box8291_14_gram23_checked box8291_14_gram24_checked

private def box8291_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram21_right.bind (run row8291Orientation.signs 5 0x8296926080a690a4a064))).map Grid.toRows)
private def box8291_14_gram25_run0 : Option (Grid 12) := box8291_14_gram25_run0Rows.map Grid.ofRows
private theorem box8291_14_gram25_run0_eq : (box8291_14_gram21_right.bind (run row8291Orientation.signs 5 0x8296926080a690a4a064)) = box8291_14_gram25_run0 := by decide +kernel

private theorem box8291_14_gram25_run : box8291_14_gram21_right.bind (run row8291Orientation.signs 5 0x8296926080a690a4a064) = box8291_14_gram25_run0 :=
  box8291_14_gram25_run0_eq

private def box8291_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram25_run0 0 0 0 4 (41145424332162) false).map Grid.toRows)
private def box8291_14_gram25_left : Option (Grid 12) := box8291_14_gram25_leftRows.map Grid.ofRows
private theorem box8291_14_gram25_left_eq : splitChild? row8291Orientation.signs box8291_14_gram25_run0 0 0 0 4 (41145424332162) false = box8291_14_gram25_left := by decide +kernel

private def box8291_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram25_run0 0 0 0 4 (41145424332162) true).map Grid.toRows)
private def box8291_14_gram25_right : Option (Grid 12) := box8291_14_gram25_rightRows.map Grid.ofRows
private theorem box8291_14_gram25_right_eq : splitChild? row8291Orientation.signs box8291_14_gram25_run0 0 0 0 4 (41145424332162) true = box8291_14_gram25_right := by decide +kernel

private def box8291_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram25_left.bind (run row8291Orientation.signs 11 0xa2868240806282408062824072307043804132404310))).map Grid.toRows)
private def box8291_14_gram26_run0 : Option (Grid 12) := box8291_14_gram26_run0Rows.map Grid.ofRows
private theorem box8291_14_gram26_run0_eq : (box8291_14_gram25_left.bind (run row8291Orientation.signs 11 0xa2868240806282408062824072307043804132404310)) = box8291_14_gram26_run0 := by decide +kernel

private theorem box8291_14_gram26_run : box8291_14_gram25_left.bind (run row8291Orientation.signs 11 0xa2868240806282408062824072307043804132404310) = box8291_14_gram26_run0 :=
  box8291_14_gram26_run0_eq

private def box8291_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram26_run0 0 0 0 6 (147718395146330) false).map Grid.toRows)
private def box8291_14_gram26_left : Option (Grid 12) := box8291_14_gram26_leftRows.map Grid.ofRows
private theorem box8291_14_gram26_left_eq : splitChild? row8291Orientation.signs box8291_14_gram26_run0 0 0 0 6 (147718395146330) false = box8291_14_gram26_left := by decide +kernel

private def box8291_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram26_run0 0 0 0 6 (147718395146330) true).map Grid.toRows)
private def box8291_14_gram26_right : Option (Grid 12) := box8291_14_gram26_rightRows.map Grid.ofRows
private theorem box8291_14_gram26_right_eq : splitChild? row8291Orientation.signs box8291_14_gram26_run0 0 0 0 6 (147718395146330) true = box8291_14_gram26_right := by decide +kernel

private def box8291_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram26_left.bind (run row8291Orientation.signs 21 0x50a885b7754087a975b850a285a054a0a780854087a980a6a286a06450a2a7808240a098906480644260))).map Grid.toRows)
private def box8291_14_gram27_run0 : Option (Grid 12) := box8291_14_gram27_run0Rows.map Grid.ofRows
private theorem box8291_14_gram27_run0_eq : (box8291_14_gram26_left.bind (run row8291Orientation.signs 21 0x50a885b7754087a975b850a285a054a0a780854087a980a6a286a06450a2a7808240a098906480644260)) = box8291_14_gram27_run0 := by decide +kernel

private theorem box8291_14_gram27_run : box8291_14_gram26_left.bind (run row8291Orientation.signs 21 0x50a885b7754087a975b850a285a054a0a780854087a980a6a286a06450a2a7808240a098906480644260) = box8291_14_gram27_run0 :=
  box8291_14_gram27_run0_eq

def box8291_14_gram27 : Tree 12 := .close 21 0x50a885b7754087a975b850a285a054a0a780854087a980a6a286a06450a2a7808240a098906480644260
private theorem box8291_14_gram27_checked : box8291_14_gram27.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram27_run (by decide +kernel)

private def box8291_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram26_right.bind (run row8291Orientation.signs 32 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5829454a250a280628240a28642a58294a09480628240a28642a5829480628240a28642a582948240a28642a580628240a2868062824080a69084a06480626140))).map Grid.toRows)
private def box8291_14_gram28_run0 : Option (Grid 12) := box8291_14_gram28_run0Rows.map Grid.ofRows
private theorem box8291_14_gram28_run0_eq : (box8291_14_gram26_right.bind (run row8291Orientation.signs 32 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5829454a250a280628240a28642a58294a09480628240a28642a5829480628240a28642a582948240a28642a580628240a2868062824080a69084a06480626140)) = box8291_14_gram28_run0 := by decide +kernel

private def box8291_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram28_run0.bind (run row8291Orientation.signs 32 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5))).map Grid.toRows)
private def box8291_14_gram28_run32 : Option (Grid 12) := box8291_14_gram28_run32Rows.map Grid.ofRows
private theorem box8291_14_gram28_run32_eq : (box8291_14_gram28_run0.bind (run row8291Orientation.signs 32 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5)) = box8291_14_gram28_run32 := by decide +kernel

private def box8291_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram28_run32.bind (run row8291Orientation.signs 32 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a2))).map Grid.toRows)
private def box8291_14_gram28_run64 : Option (Grid 12) := box8291_14_gram28_run64Rows.map Grid.ofRows
private theorem box8291_14_gram28_run64_eq : (box8291_14_gram28_run32.bind (run row8291Orientation.signs 32 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a2)) = box8291_14_gram28_run64 := by decide +kernel

private def box8291_14_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram28_run64.bind (run row8291Orientation.signs 12 0xb08780a687b580b575b470b450b4b074b054704354a2a042))).map Grid.toRows)
private def box8291_14_gram28_run96 : Option (Grid 12) := box8291_14_gram28_run96Rows.map Grid.ofRows
private theorem box8291_14_gram28_run96_eq : (box8291_14_gram28_run64.bind (run row8291Orientation.signs 12 0xb08780a687b580b575b470b450b4b074b054704354a2a042)) = box8291_14_gram28_run96 := by decide +kernel

private theorem box8291_14_gram28_run : box8291_14_gram26_right.bind (run row8291Orientation.signs 108 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5829454a250a280628240a28642a58294a09480628240a28642a5829480628240a28642a582948240a28642a580628240a2868062824080a69084a06480626140) = box8291_14_gram28_run96 :=
  run_from_eq row8291Orientation.signs 32 76 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5829454a250a280628240a28642a58294a09480628240a28642a5829480628240a28642a582948240a28642a580628240a2868062824080a69084a06480626140 box8291_14_gram28_run0_eq (run_from_eq row8291Orientation.signs 32 44 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5 box8291_14_gram28_run32_eq (run_from_eq row8291Orientation.signs 32 12 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a2 box8291_14_gram28_run64_eq (box8291_14_gram28_run96_eq)))

def box8291_14_gram28 : Tree 12 := .close 108 0xb08780a687b580b575b470b450b4b074b054704354a2a042504285a0b4807540432087a975b885b7a28642a5b04354a250a28062b052a742b342a042504285a0b4807540824087a9a286b2a542a5826472547054b07354a250a2a7928062b052b342a042726175408240724032402140a2869286b2a542a58294705454a250a28062a04250428240a28642a58294806275408240a28642a5829454a250a280628240a28642a58294a09480628240a28642a5829480628240a28642a582948240a28642a580628240a2868062824080a69084a06480626140
private theorem box8291_14_gram28_checked : box8291_14_gram28.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram28_run (by decide +kernel)

def box8291_14_gram26 : Tree 12 := .split 11 0xa2868240806282408062824072307043804132404310 0 6 (147718395146330) box8291_14_gram27 box8291_14_gram28
private theorem box8291_14_gram26_checked : box8291_14_gram26.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram26_run box8291_14_gram26_left_eq box8291_14_gram26_right_eq box8291_14_gram27_checked box8291_14_gram28_checked

private def box8291_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram25_right.bind (run row8291Orientation.signs 32 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286928642a5a094507454a250a2a792904282407240a286928642a5a09490848240a2868062824080628240723080a682968094a064704390429261324021404310))).map Grid.toRows)
private def box8291_14_gram29_run0 : Option (Grid 12) := box8291_14_gram29_run0Rows.map Grid.ofRows
private theorem box8291_14_gram29_run0_eq : (box8291_14_gram25_right.bind (run row8291Orientation.signs 32 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286928642a5a094507454a250a2a792904282407240a286928642a5a09490848240a2868062824080628240723080a682968094a064704390429261324021404310)) = box8291_14_gram29_run0 := by decide +kernel

private def box8291_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram29_run0.bind (run row8291Orientation.signs 32 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286))).map Grid.toRows)
private def box8291_14_gram29_run32 : Option (Grid 12) := box8291_14_gram29_run32Rows.map Grid.ofRows
private theorem box8291_14_gram29_run32_eq : (box8291_14_gram29_run0.bind (run row8291Orientation.signs 32 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286)) = box8291_14_gram29_run32 := by decide +kernel

private def box8291_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram29_run32.bind (run row8291Orientation.signs 19 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243))).map Grid.toRows)
private def box8291_14_gram29_run64 : Option (Grid 12) := box8291_14_gram29_run64Rows.map Grid.ofRows
private theorem box8291_14_gram29_run64_eq : (box8291_14_gram29_run32.bind (run row8291Orientation.signs 19 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243)) = box8291_14_gram29_run64 := by decide +kernel

private theorem box8291_14_gram29_run : box8291_14_gram25_right.bind (run row8291Orientation.signs 83 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286928642a5a094507454a250a2a792904282407240a286928642a5a09490848240a2868062824080628240723080a682968094a064704390429261324021404310) = box8291_14_gram29_run64 :=
  run_from_eq row8291Orientation.signs 32 51 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286928642a5a094507454a250a2a792904282407240a286928642a5a09490848240a2868062824080628240723080a682968094a064704390429261324021404310 box8291_14_gram29_run0_eq (run_from_eq row8291Orientation.signs 32 19 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286 box8291_14_gram29_run32_eq (box8291_14_gram29_run64_eq))

def box8291_14_gram29 : Tree 12 := .close 83 0xb2a5ba80b240b087b074b042b480b243b0438062b052b342b48087a9b38742a582945074b243b04354a250a2a792b052b342754083407240324087a9b097b487b387a28642a5a0945074b24354a250a2a7928062b34290427540834082407240324087a9a286928642a5a094507454a250a2a792904282407240a286928642a5a09490848240a2868062824080628240723080a682968094a064704390429261324021404310
private theorem box8291_14_gram29_checked : box8291_14_gram29.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram29_run (by decide +kernel)

def box8291_14_gram25 : Tree 12 := .split 5 0x8296926080a690a4a064 0 4 (41145424332162) box8291_14_gram26 box8291_14_gram29
private theorem box8291_14_gram25_checked : box8291_14_gram25.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram25_run box8291_14_gram25_left_eq box8291_14_gram25_right_eq box8291_14_gram26_checked box8291_14_gram29_checked

def box8291_14_gram21 : Tree 12 := .split 3 0x703171439041 0 6 (136905664883819) box8291_14_gram22 box8291_14_gram25
private theorem box8291_14_gram21_checked : box8291_14_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram21_run box8291_14_gram21_left_eq box8291_14_gram21_right_eq box8291_14_gram22_checked box8291_14_gram25_checked

private def box8291_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram20_right.bind (run row8291Orientation.signs 11 0x7621724072308296907470439261a041324021404310))).map Grid.toRows)
private def box8291_14_gram30_run0 : Option (Grid 12) := box8291_14_gram30_run0Rows.map Grid.ofRows
private theorem box8291_14_gram30_run0_eq : (box8291_14_gram20_right.bind (run row8291Orientation.signs 11 0x7621724072308296907470439261a041324021404310)) = box8291_14_gram30_run0 := by decide +kernel

private theorem box8291_14_gram30_run : box8291_14_gram20_right.bind (run row8291Orientation.signs 11 0x7621724072308296907470439261a041324021404310) = box8291_14_gram30_run0 :=
  box8291_14_gram30_run0_eq

private def box8291_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram30_run0 0 0 0 6 (136905664883819) false).map Grid.toRows)
private def box8291_14_gram30_left : Option (Grid 12) := box8291_14_gram30_leftRows.map Grid.ofRows
private theorem box8291_14_gram30_left_eq : splitChild? row8291Orientation.signs box8291_14_gram30_run0 0 0 0 6 (136905664883819) false = box8291_14_gram30_left := by decide +kernel

private def box8291_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram30_run0 0 0 0 6 (136905664883819) true).map Grid.toRows)
private def box8291_14_gram30_right : Option (Grid 12) := box8291_14_gram30_rightRows.map Grid.ofRows
private theorem box8291_14_gram30_right_eq : splitChild? row8291Orientation.signs box8291_14_gram30_run0 0 0 0 6 (136905664883819) true = box8291_14_gram30_right := by decide +kernel

private theorem box8291_14_gram31_run : box8291_14_gram30_left.bind (run row8291Orientation.signs 0 0x0) = box8291_14_gram30_left :=
  run_from_zero row8291Orientation.signs 0 box8291_14_gram30_left

private def box8291_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram30_left 0 0 0 4 (65879548479066) false).map Grid.toRows)
private def box8291_14_gram31_left : Option (Grid 12) := box8291_14_gram31_leftRows.map Grid.ofRows
private theorem box8291_14_gram31_left_eq : splitChild? row8291Orientation.signs box8291_14_gram30_left 0 0 0 4 (65879548479066) false = box8291_14_gram31_left := by decide +kernel

private def box8291_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram30_left 0 0 0 4 (65879548479066) true).map Grid.toRows)
private def box8291_14_gram31_right : Option (Grid 12) := box8291_14_gram31_rightRows.map Grid.ofRows
private theorem box8291_14_gram31_right_eq : splitChild? row8291Orientation.signs box8291_14_gram30_left 0 0 0 4 (65879548479066) true = box8291_14_gram31_right := by decide +kernel

private def box8291_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram31_left.bind (run row8291Orientation.signs 32 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6a2866374507454a250a2a340834087a976a9b0978296a094a79290429261754072403240214042a5a286908454a280628296a286704392616341804121404310))).map Grid.toRows)
private def box8291_14_gram32_run0 : Option (Grid 12) := box8291_14_gram32_run0Rows.map Grid.ofRows
private theorem box8291_14_gram32_run0_eq : (box8291_14_gram31_left.bind (run row8291Orientation.signs 32 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6a2866374507454a250a2a340834087a976a9b0978296a094a79290429261754072403240214042a5a286908454a280628296a286704392616341804121404310)) = box8291_14_gram32_run0 := by decide +kernel

private def box8291_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram32_run0.bind (run row8291Orientation.signs 32 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6))).map Grid.toRows)
private def box8291_14_gram32_run32 : Option (Grid 12) := box8291_14_gram32_run32Rows.map Grid.ofRows
private theorem box8291_14_gram32_run32_eq : (box8291_14_gram32_run0.bind (run row8291Orientation.signs 32 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6)) = box8291_14_gram32_run32 := by decide +kernel

private def box8291_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram32_run32.bind (run row8291Orientation.signs 32 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b4807540))).map Grid.toRows)
private def box8291_14_gram32_run64 : Option (Grid 12) := box8291_14_gram32_run64Rows.map Grid.ofRows
private theorem box8291_14_gram32_run64_eq : (box8291_14_gram32_run32.bind (run row8291Orientation.signs 32 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b4807540)) = box8291_14_gram32_run64 := by decide +kernel

private def box8291_14_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram32_run64.bind (run row8291Orientation.signs 26 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a286))).map Grid.toRows)
private def box8291_14_gram32_run96 : Option (Grid 12) := box8291_14_gram32_run96Rows.map Grid.ofRows
private theorem box8291_14_gram32_run96_eq : (box8291_14_gram32_run64.bind (run row8291Orientation.signs 26 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a286)) = box8291_14_gram32_run96 := by decide +kernel

private theorem box8291_14_gram32_run : box8291_14_gram31_left.bind (run row8291Orientation.signs 122 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6a2866374507454a250a2a340834087a976a9b0978296a094a79290429261754072403240214042a5a286908454a280628296a286704392616341804121404310) = box8291_14_gram32_run96 :=
  run_from_eq row8291Orientation.signs 32 90 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6a2866374507454a250a2a340834087a976a9b0978296a094a79290429261754072403240214042a5a286908454a280628296a286704392616341804121404310 box8291_14_gram32_run0_eq (run_from_eq row8291Orientation.signs 32 58 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6 box8291_14_gram32_run32_eq (run_from_eq row8291Orientation.signs 32 26 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b4807540 box8291_14_gram32_run64_eq (box8291_14_gram32_run96_eq)))

def box8291_14_gram32 : Tree 12 := .close 122 0xb07676947043b042743276b0b4804270b2403240b6a880b7b08772b5b2a542a58062ba52b042ba80b4807540b24087a9b087a2868294a094b04354a28062b052b3429042b48042a55074b243b04354a250a2a792b052b342b4807540b38783a6a28663745074b243b04350a2b052b342b480754087a976a9b38783a68296a09463745074b243b04354a2a792b052b34290429261754072403240214087a976a942a55074b24354a250a2a7927540b487b38783a6a2866374507454a250a2a340834087a976a9b0978296a094a79290429261754072403240214042a5a286908454a280628296a286704392616341804121404310
private theorem box8291_14_gram32_checked : box8291_14_gram32.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram32_run (by decide +kernel)

private def box8291_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram31_right.bind (run row8291Orientation.signs 32 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a0945074724354a250a2904292613240214087a9b0978296a28642a58294a094a79290429261834072402140a28642a58296a28682949084704380629261a041804121404310))).map Grid.toRows)
private def box8291_14_gram33_run0 : Option (Grid 12) := box8291_14_gram33_run0Rows.map Grid.ofRows
private theorem box8291_14_gram33_run0_eq : (box8291_14_gram31_right.bind (run row8291Orientation.signs 32 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a0945074724354a250a2904292613240214087a9b0978296a28642a58294a094a79290429261834072402140a28642a58296a28682949084704380629261a041804121404310)) = box8291_14_gram33_run0 := by decide +kernel

private def box8291_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram33_run0.bind (run row8291Orientation.signs 32 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a09450747243))).map Grid.toRows)
private def box8291_14_gram33_run32 : Option (Grid 12) := box8291_14_gram33_run32Rows.map Grid.ofRows
private theorem box8291_14_gram33_run32_eq : (box8291_14_gram33_run0.bind (run row8291Orientation.signs 32 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a09450747243)) = box8291_14_gram33_run32 := by decide +kernel

private def box8291_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram33_run32.bind (run row8291Orientation.signs 13 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a286))).map Grid.toRows)
private def box8291_14_gram33_run64 : Option (Grid 12) := box8291_14_gram33_run64Rows.map Grid.ofRows
private theorem box8291_14_gram33_run64_eq : (box8291_14_gram33_run32.bind (run row8291Orientation.signs 13 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a286)) = box8291_14_gram33_run64 := by decide +kernel

private theorem box8291_14_gram33_run : box8291_14_gram31_right.bind (run row8291Orientation.signs 77 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a0945074724354a250a2904292613240214087a9b0978296a28642a58294a094a79290429261834072402140a28642a58296a28682949084704380629261a041804121404310) = box8291_14_gram33_run64 :=
  run_from_eq row8291Orientation.signs 32 45 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a0945074724354a250a2904292613240214087a9b0978296a28642a58294a094a79290429261834072402140a28642a58296a28682949084704380629261a041804121404310 box8291_14_gram33_run0_eq (run_from_eq row8291Orientation.signs 32 13 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a09450747243 box8291_14_gram33_run32_eq (box8291_14_gram33_run64_eq))

def box8291_14_gram33 : Tree 12 := .close 77 0x72b5b2a5b2437243b342ba80b4807540b2403240b387b087a28642a58294a0948062b05290429261214087a98296a28642a582945074b243b04354a250a2a7929261754032402140b487b3878296a28642a58294a0945074724354a250a2904292613240214087a9b0978296a28642a58294a094a79290429261834072402140a28642a58296a28682949084704380629261a041804121404310
private theorem box8291_14_gram33_checked : box8291_14_gram33.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram33_run (by decide +kernel)

def box8291_14_gram31 : Tree 12 := .split 0 0x0 0 4 (65879548479066) box8291_14_gram32 box8291_14_gram33
private theorem box8291_14_gram31_checked : box8291_14_gram31.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram31_run box8291_14_gram31_left_eq box8291_14_gram31_right_eq box8291_14_gram32_checked box8291_14_gram33_checked

private def box8291_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram30_right.bind (run row8291Orientation.signs 32 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286a08642a58294b24350a2806250428790829083403240b387a2869286a08642a58290a28692869084806287908290b09783a680a690a4a364a064906280626340))).map Grid.toRows)
private def box8291_14_gram34_run0 : Option (Grid 12) := box8291_14_gram34_run0Rows.map Grid.ofRows
private theorem box8291_14_gram34_run0_eq : (box8291_14_gram30_right.bind (run row8291Orientation.signs 32 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286a08642a58294b24350a2806250428790829083403240b387a2869286a08642a58290a28692869084806287908290b09783a680a690a4a364a064906280626340)) = box8291_14_gram34_run0 := by decide +kernel

private def box8291_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram34_run0.bind (run row8291Orientation.signs 32 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286))).map Grid.toRows)
private def box8291_14_gram34_run32 : Option (Grid 12) := box8291_14_gram34_run32Rows.map Grid.ofRows
private theorem box8291_14_gram34_run32_eq : (box8291_14_gram34_run0.bind (run row8291Orientation.signs 32 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286)) = box8291_14_gram34_run32 := by decide +kernel

private def box8291_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram34_run32.bind (run row8291Orientation.signs 27 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a48294))).map Grid.toRows)
private def box8291_14_gram34_run64 : Option (Grid 12) := box8291_14_gram34_run64Rows.map Grid.ofRows
private theorem box8291_14_gram34_run64_eq : (box8291_14_gram34_run32.bind (run row8291Orientation.signs 27 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a48294)) = box8291_14_gram34_run64 := by decide +kernel

private theorem box8291_14_gram34_run : box8291_14_gram30_right.bind (run row8291Orientation.signs 91 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286a08642a58294b24350a2806250428790829083403240b387a2869286a08642a58290a28692869084806287908290b09783a680a690a4a364a064906280626340) = box8291_14_gram34_run64 :=
  run_from_eq row8291Orientation.signs 32 59 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286a08642a58294b24350a2806250428790829083403240b387a2869286a08642a58290a28692869084806287908290b09783a680a690a4a364a064906280626340 box8291_14_gram34_run0_eq (run_from_eq row8291Orientation.signs 32 27 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286 box8291_14_gram34_run32_eq (box8291_14_gram34_run64_eq))

def box8291_14_gram34 : Tree 12 := .close 91 0xb970b95095a885b7b08790865074b04354a250a28062b052b34285a0b9809580b480754087a985b7b387a286a086b2a542a595a482945074b243b04354a250a2a7928062b052b34287908290b480754072403240b387a2869286a08642a58294b243b04354a250a28062b05287908290b387a2869286a08642a58294b24350a2806250428790829083403240b387a2869286a08642a58290a28692869084806287908290b09783a680a690a4a364a064906280626340
private theorem box8291_14_gram34_checked : box8291_14_gram34.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram34_run (by decide +kernel)

def box8291_14_gram30 : Tree 12 := .split 11 0x7621724072308296907470439261a041324021404310 0 6 (136905664883819) box8291_14_gram31 box8291_14_gram34
private theorem box8291_14_gram30_checked : box8291_14_gram30.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram30_run box8291_14_gram30_left_eq box8291_14_gram30_right_eq box8291_14_gram31_checked box8291_14_gram34_checked

def box8291_14_gram20 : Tree 12 := .split 0 0x0 0 4 (53512486405614) box8291_14_gram21 box8291_14_gram30
private theorem box8291_14_gram20_checked : box8291_14_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram20_run box8291_14_gram20_left_eq box8291_14_gram20_right_eq box8291_14_gram21_checked box8291_14_gram30_checked

private def box8291_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram19_right.bind (run row8291Orientation.signs 26 0x2064406242a5a28682948290428642a5809490628290a28692869062829092868094908490628290926090a880a68094a0649062))).map Grid.toRows)
private def box8291_14_gram35_run0 : Option (Grid 12) := box8291_14_gram35_run0Rows.map Grid.ofRows
private theorem box8291_14_gram35_run0_eq : (box8291_14_gram19_right.bind (run row8291Orientation.signs 26 0x2064406242a5a28682948290428642a5809490628290a28692869062829092868094908490628290926090a880a68094a0649062)) = box8291_14_gram35_run0 := by decide +kernel

private theorem box8291_14_gram35_run : box8291_14_gram19_right.bind (run row8291Orientation.signs 26 0x2064406242a5a28682948290428642a5809490628290a28692869062829092868094908490628290926090a880a68094a0649062) = box8291_14_gram35_run0 :=
  box8291_14_gram35_run0_eq

def box8291_14_gram35 : Tree 12 := .close 26 0x2064406242a5a28682948290428642a5809490628290a28692869062829092868094908490628290926090a880a68094a0649062
private theorem box8291_14_gram35_checked : box8291_14_gram35.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram35_run (by decide +kernel)

def box8291_14_gram19 : Tree 12 := .split 0 0x0 0 6 (158531125408841) box8291_14_gram20 box8291_14_gram35
theorem box8291_14_gram19_checked : box8291_14_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram19_run box8291_14_gram19_left_eq box8291_14_gram19_right_eq box8291_14_gram20_checked box8291_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
