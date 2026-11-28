module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram175_left.bind (run row27679Orientation.signs 2 0x73414031))).map Grid.toRows)
private def box27679_11_gram176_run0 : Option (Grid 12) := box27679_11_gram176_run0Rows.map Grid.ofRows
private theorem box27679_11_gram176_run0_eq : (box27679_11_gram175_left.bind (run row27679Orientation.signs 2 0x73414031)) = box27679_11_gram176_run0 := by decide +kernel

private theorem box27679_11_gram176_run : box27679_11_gram175_left.bind (run row27679Orientation.signs 2 0x73414031) = box27679_11_gram176_run0 :=
  box27679_11_gram176_run0_eq

private def box27679_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram176_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27679_11_gram176_left : Option (Grid 12) := box27679_11_gram176_leftRows.map Grid.ofRows
private theorem box27679_11_gram176_left_eq : splitChild? row27679Orientation.signs box27679_11_gram176_run0 0 0 1 7 (-89054781483540) false = box27679_11_gram176_left := by decide +kernel

private def box27679_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram176_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27679_11_gram176_right : Option (Grid 12) := box27679_11_gram176_rightRows.map Grid.ofRows
private theorem box27679_11_gram176_right_eq : splitChild? row27679Orientation.signs box27679_11_gram176_run0 0 0 1 7 (-89054781483540) true = box27679_11_gram176_right := by decide +kernel

private def box27679_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram176_left.bind (run row27679Orientation.signs 3 0x327070417031))).map Grid.toRows)
private def box27679_11_gram177_run0 : Option (Grid 12) := box27679_11_gram177_run0Rows.map Grid.ofRows
private theorem box27679_11_gram177_run0_eq : (box27679_11_gram176_left.bind (run row27679Orientation.signs 3 0x327070417031)) = box27679_11_gram177_run0 := by decide +kernel

private theorem box27679_11_gram177_run : box27679_11_gram176_left.bind (run row27679Orientation.signs 3 0x327070417031) = box27679_11_gram177_run0 :=
  box27679_11_gram177_run0_eq

private def box27679_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram177_run0 0 0 3 4 (151142998268778) false).map Grid.toRows)
private def box27679_11_gram177_left : Option (Grid 12) := box27679_11_gram177_leftRows.map Grid.ofRows
private theorem box27679_11_gram177_left_eq : splitChild? row27679Orientation.signs box27679_11_gram177_run0 0 0 3 4 (151142998268778) false = box27679_11_gram177_left := by decide +kernel

private def box27679_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram177_run0 0 0 3 4 (151142998268778) true).map Grid.toRows)
private def box27679_11_gram177_right : Option (Grid 12) := box27679_11_gram177_rightRows.map Grid.ofRows
private theorem box27679_11_gram177_right_eq : splitChild? row27679Orientation.signs box27679_11_gram177_run0 0 0 3 4 (151142998268778) true = box27679_11_gram177_right := by decide +kernel

private def box27679_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram177_left.bind (run row27679Orientation.signs 20 0x547175a3a387a897a397a973987182719741a387a8b4819381739843914390438043734154314031))).map Grid.toRows)
private def box27679_11_gram178_run0 : Option (Grid 12) := box27679_11_gram178_run0Rows.map Grid.ofRows
private theorem box27679_11_gram178_run0_eq : (box27679_11_gram177_left.bind (run row27679Orientation.signs 20 0x547175a3a387a897a397a973987182719741a387a8b4819381739843914390438043734154314031)) = box27679_11_gram178_run0 := by decide +kernel

private theorem box27679_11_gram178_run : box27679_11_gram177_left.bind (run row27679Orientation.signs 20 0x547175a3a387a897a397a973987182719741a387a8b4819381739843914390438043734154314031) = box27679_11_gram178_run0 :=
  box27679_11_gram178_run0_eq

private def box27679_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram178_run0 0 0 1 7 (-93594696560572) false).map Grid.toRows)
private def box27679_11_gram178_left : Option (Grid 12) := box27679_11_gram178_leftRows.map Grid.ofRows
private theorem box27679_11_gram178_left_eq : splitChild? row27679Orientation.signs box27679_11_gram178_run0 0 0 1 7 (-93594696560572) false = box27679_11_gram178_left := by decide +kernel

private def box27679_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram178_run0 0 0 1 7 (-93594696560572) true).map Grid.toRows)
private def box27679_11_gram178_right : Option (Grid 12) := box27679_11_gram178_rightRows.map Grid.ofRows
private theorem box27679_11_gram178_right_eq : splitChild? row27679Orientation.signs box27679_11_gram178_run0 0 0 1 7 (-93594696560572) true = box27679_11_gram178_right := by decide +kernel

private def box27679_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram178_left.bind (run row27679Orientation.signs 32 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b49092703270b398a897a397a387a187a087a895a095b084a17475a384939873a473827352738173a073807398719571857182713271974175417341534170415041))).map Grid.toRows)
private def box27679_11_gram179_run0 : Option (Grid 12) := box27679_11_gram179_run0Rows.map Grid.ofRows
private theorem box27679_11_gram179_run0_eq : (box27679_11_gram178_left.bind (run row27679Orientation.signs 32 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b49092703270b398a897a397a387a187a087a895a095b084a17475a384939873a473827352738173a073807398719571857182713271974175417341534170415041)) = box27679_11_gram179_run0 := by decide +kernel

private def box27679_11_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram179_run0.bind (run row27679Orientation.signs 32 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b490))).map Grid.toRows)
private def box27679_11_gram179_run32 : Option (Grid 12) := box27679_11_gram179_run32Rows.map Grid.ofRows
private theorem box27679_11_gram179_run32_eq : (box27679_11_gram179_run0.bind (run row27679Orientation.signs 32 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b490)) = box27679_11_gram179_run32 := by decide +kernel

private def box27679_11_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram179_run32.bind (run row27679Orientation.signs 4 0x85baa8b9b5a9a895))).map Grid.toRows)
private def box27679_11_gram179_run64 : Option (Grid 12) := box27679_11_gram179_run64Rows.map Grid.ofRows
private theorem box27679_11_gram179_run64_eq : (box27679_11_gram179_run32.bind (run row27679Orientation.signs 4 0x85baa8b9b5a9a895)) = box27679_11_gram179_run64 := by decide +kernel

private theorem box27679_11_gram179_run : box27679_11_gram178_left.bind (run row27679Orientation.signs 68 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b49092703270b398a897a397a387a187a087a895a095b084a17475a384939873a473827352738173a073807398719571857182713271974175417341534170415041) = box27679_11_gram179_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b49092703270b398a897a397a387a187a087a895a095b084a17475a384939873a473827352738173a073807398719571857182713271974175417341534170415041 box27679_11_gram179_run0_eq (run_from_eq row27679Orientation.signs 32 4 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b490 box27679_11_gram179_run32_eq (box27679_11_gram179_run64_eq))

def box27679_11_gram179 : Tree 12 := .close 68 0x85baa8b9b5a9a895a965a6738573a35276327532957152715341a9b085ba63b9a287a0875296a395a095b08475a3b6732173b5437632b781a8719571857184715471a9b0b790b49092703270b398a897a397a387a187a087a895a095b084a17475a384939873a473827352738173a073807398719571857182713271974175417341534170415041
private theorem box27679_11_gram179_checked : box27679_11_gram179.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram178_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram179_run (by decide +kernel)

private def box27679_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram178_right.bind (run row27679Orientation.signs 32 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387a287a187759675a3b6737632b781a871957192703270b398b198a897a397a387a187a895a17475a39873a4738273817321739871957185719741734153417041))).map Grid.toRows)
private def box27679_11_gram180_run0 : Option (Grid 12) := box27679_11_gram180_run0Rows.map Grid.ofRows
private theorem box27679_11_gram180_run0_eq : (box27679_11_gram178_right.bind (run row27679Orientation.signs 32 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387a287a187759675a3b6737632b781a871957192703270b398b198a897a397a387a187a895a17475a39873a4738273817321739871957185719741734153417041)) = box27679_11_gram180_run0 := by decide +kernel

private def box27679_11_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram180_run0.bind (run row27679Orientation.signs 24 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387))).map Grid.toRows)
private def box27679_11_gram180_run32 : Option (Grid 12) := box27679_11_gram180_run32Rows.map Grid.ofRows
private theorem box27679_11_gram180_run32_eq : (box27679_11_gram180_run0.bind (run row27679Orientation.signs 24 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387)) = box27679_11_gram180_run32 := by decide +kernel

private theorem box27679_11_gram180_run : box27679_11_gram178_right.bind (run row27679Orientation.signs 56 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387a287a187759675a3b6737632b781a871957192703270b398b198a897a397a387a187a895a17475a39873a4738273817321739871957185719741734153417041) = box27679_11_gram180_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387a287a187759675a3b6737632b781a871957192703270b398b198a897a397a387a187a895a17475a39873a4738273817321739871957185719741734153417041 box27679_11_gram180_run0_eq (box27679_11_gram180_run32_eq)

def box27679_11_gram180 : Tree 12 := .close 56 0x219661a5a6759275a1759765926575a352a3a673a273a352957153a775965296a36575a3a67352737632957163b9a387a287a187759675a3b6737632b781a871957192703270b398b198a897a397a387a187a895a17475a39873a4738273817321739871957185719741734153417041
private theorem box27679_11_gram180_checked : box27679_11_gram180.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram180_run (by decide +kernel)

def box27679_11_gram178 : Tree 12 := .split 20 0x547175a3a387a897a397a973987182719741a387a8b4819381739843914390438043734154314031 1 7 (-93594696560572) box27679_11_gram179 box27679_11_gram180
private theorem box27679_11_gram178_checked : box27679_11_gram178.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram177_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram178_run box27679_11_gram178_left_eq box27679_11_gram178_right_eq box27679_11_gram179_checked box27679_11_gram180_checked

private def box27679_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram177_right.bind (run row27679Orientation.signs 32 0x75a3534150415471543175a3a387b490a897a397b084b283b083827398718271974142313270a087a8b4b38481938173217380739843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram181_run0 : Option (Grid 12) := box27679_11_gram181_run0Rows.map Grid.ofRows
private theorem box27679_11_gram181_run0_eq : (box27679_11_gram177_right.bind (run row27679Orientation.signs 32 0x75a3534150415471543175a3a387b490a897a397b084b283b083827398718271974142313270a087a8b4b38481938173217380739843914390438043734170414031)) = box27679_11_gram181_run0 := by decide +kernel

private def box27679_11_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram181_run0.bind (run row27679Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27679_11_gram181_run32 : Option (Grid 12) := box27679_11_gram181_run32Rows.map Grid.ofRows
private theorem box27679_11_gram181_run32_eq : (box27679_11_gram181_run0.bind (run row27679Orientation.signs 1 0x75a3)) = box27679_11_gram181_run32 := by decide +kernel

private theorem box27679_11_gram181_run : box27679_11_gram177_right.bind (run row27679Orientation.signs 33 0x75a3534150415471543175a3a387b490a897a397b084b283b083827398718271974142313270a087a8b4b38481938173217380739843914390438043734170414031) = box27679_11_gram181_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x75a3534150415471543175a3a387b490a897a397b084b283b083827398718271974142313270a087a8b4b38481938173217380739843914390438043734170414031 box27679_11_gram181_run0_eq (box27679_11_gram181_run32_eq)

private def box27679_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram181_run32 0 0 1 7 (-93594696560572) false).map Grid.toRows)
private def box27679_11_gram181_left : Option (Grid 12) := box27679_11_gram181_leftRows.map Grid.ofRows
private theorem box27679_11_gram181_left_eq : splitChild? row27679Orientation.signs box27679_11_gram181_run32 0 0 1 7 (-93594696560572) false = box27679_11_gram181_left := by decide +kernel

private def box27679_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram181_run32 0 0 1 7 (-93594696560572) true).map Grid.toRows)
private def box27679_11_gram181_right : Option (Grid 12) := box27679_11_gram181_rightRows.map Grid.ofRows
private theorem box27679_11_gram181_right_eq : splitChild? row27679Orientation.signs box27679_11_gram181_run32 0 0 1 7 (-93594696560572) true = box27679_11_gram181_right := by decide +kernel

private def box27679_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram181_left.bind (run row27679Orientation.signs 32 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132b781b2819871957185718471547185415341a9b0b790b490927042703270a397a387a095b08475a3a97381732173a07380739571847154718271974173417041))).map Grid.toRows)
private def box27679_11_gram182_run0 : Option (Grid 12) := box27679_11_gram182_run0Rows.map Grid.ofRows
private theorem box27679_11_gram182_run0_eq : (box27679_11_gram181_left.bind (run row27679Orientation.signs 32 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132b781b2819871957185718471547185415341a9b0b790b490927042703270a397a387a095b08475a3a97381732173a07380739571847154718271974173417041)) = box27679_11_gram182_run0 := by decide +kernel

private def box27679_11_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram182_run0.bind (run row27679Orientation.signs 32 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132))).map Grid.toRows)
private def box27679_11_gram182_run32 : Option (Grid 12) := box27679_11_gram182_run32Rows.map Grid.ofRows
private theorem box27679_11_gram182_run32_eq : (box27679_11_gram182_run0.bind (run row27679Orientation.signs 32 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132)) = box27679_11_gram182_run32 := by decide +kernel

private def box27679_11_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram182_run32.bind (run row27679Orientation.signs 29 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387))).map Grid.toRows)
private def box27679_11_gram182_run64 : Option (Grid 12) := box27679_11_gram182_run64Rows.map Grid.ofRows
private theorem box27679_11_gram182_run64_eq : (box27679_11_gram182_run32.bind (run row27679Orientation.signs 29 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387)) = box27679_11_gram182_run64 := by decide +kernel

private theorem box27679_11_gram182_run : box27679_11_gram181_left.bind (run row27679Orientation.signs 93 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132b781b2819871957185718471547185415341a9b0b790b490927042703270a397a387a095b08475a3a97381732173a07380739571847154718271974173417041) = box27679_11_gram182_run64 :=
  run_from_eq row27679Orientation.signs 32 61 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132b781b2819871957185718471547185415341a9b0b790b490927042703270a397a387a095b08475a3a97381732173a07380739571847154718271974173417041 box27679_11_gram182_run0_eq (run_from_eq row27679Orientation.signs 32 29 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132 box27679_11_gram182_run32_eq (box27679_11_gram182_run64_eq))

def box27679_11_gram182 : Tree 12 := .close 93 0x52b9b5a992a65296957676a5b2a592a5a695a965b584b28475a352a3a6738573a273a352763275329571857154715341a9b0b49063b985a7a387a287a08775965296a095b684b08475a352737632a87195715471a3715341862186b9b398a897649763976197a387a1877596a89575a39873b67382737632a132b781b2819871957185718471547185415341a9b0b790b490927042703270a397a387a095b08475a3a97381732173a07380739571847154718271974173417041
private theorem box27679_11_gram182_checked : box27679_11_gram182.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram181_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram182_run (by decide +kernel)

private def box27679_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram181_right.bind (run row27679Orientation.signs 32 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a17321737632987195718571847154715341a9b0b4909270327085baa1b8a897a3976197a097a387b184b08475a3b783a9738173a0738073b5437632987184715471974173417041))).map Grid.toRows)
private def box27679_11_gram183_run0 : Option (Grid 12) := box27679_11_gram183_run0Rows.map Grid.ofRows
private theorem box27679_11_gram183_run0_eq : (box27679_11_gram181_right.bind (run row27679Orientation.signs 32 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a17321737632987195718571847154715341a9b0b4909270327085baa1b8a897a3976197a097a387b184b08475a3b783a9738173a0738073b5437632987184715471974173417041)) = box27679_11_gram183_run0 := by decide +kernel

private def box27679_11_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram183_run0.bind (run row27679Orientation.signs 32 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a173217376329871))).map Grid.toRows)
private def box27679_11_gram183_run32 : Option (Grid 12) := box27679_11_gram183_run32Rows.map Grid.ofRows
private theorem box27679_11_gram183_run32_eq : (box27679_11_gram183_run0.bind (run row27679Orientation.signs 32 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a173217376329871)) = box27679_11_gram183_run32 := by decide +kernel

private def box27679_11_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram183_run32.bind (run row27679Orientation.signs 32 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b084))).map Grid.toRows)
private def box27679_11_gram183_run64 : Option (Grid 12) := box27679_11_gram183_run64Rows.map Grid.ofRows
private theorem box27679_11_gram183_run64_eq : (box27679_11_gram183_run32.bind (run row27679Orientation.signs 32 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b084)) = box27679_11_gram183_run64 := by decide +kernel

private def box27679_11_gram183_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram183_run64.bind (run row27679Orientation.signs 4 0xa2b992a6b296a296))).map Grid.toRows)
private def box27679_11_gram183_run96 : Option (Grid 12) := box27679_11_gram183_run96Rows.map Grid.ofRows
private theorem box27679_11_gram183_run96_eq : (box27679_11_gram183_run64.bind (run row27679Orientation.signs 4 0xa2b992a6b296a296)) = box27679_11_gram183_run96 := by decide +kernel

private theorem box27679_11_gram183_run : box27679_11_gram181_right.bind (run row27679Orientation.signs 100 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a17321737632987195718571847154715341a9b0b4909270327085baa1b8a897a3976197a097a387b184b08475a3b783a9738173a0738073b5437632987184715471974173417041) = box27679_11_gram183_run96 :=
  run_from_eq row27679Orientation.signs 32 68 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a17321737632987195718571847154715341a9b0b4909270327085baa1b8a897a3976197a097a387b184b08475a3b783a9738173a0738073b5437632987184715471974173417041 box27679_11_gram183_run0_eq (run_from_eq row27679Orientation.signs 32 36 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a173217376329871 box27679_11_gram183_run32_eq (run_from_eq row27679Orientation.signs 32 4 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b084 box27679_11_gram183_run64_eq (box27679_11_gram183_run96_eq)))

def box27679_11_gram183 : Tree 12 := .close 100 0xa2b992a6b296a296b2a592a5a695a9659265b584b28452a3a6738573a273a3527632753295718571547153715341a9b0b49063b985a7a387a287a0877596b2965296a095b684b08475a35273a87195715471534164318621a9b0b49086b9b398a89764976197a387a087759661a5a895a095a165b08475a39873b673a6738273a17321737632987195718571847154715341a9b0b4909270327085baa1b8a897a3976197a097a387b184b08475a3b783a9738173a0738073b5437632987184715471974173417041
private theorem box27679_11_gram183_checked : box27679_11_gram183.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram181_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram183_run (by decide +kernel)

def box27679_11_gram181 : Tree 12 := .split 33 0x75a3534150415471543175a3a387b490a897a397b084b283b083827398718271974142313270a087a8b4b38481938173217380739843914390438043734170414031 1 7 (-93594696560572) box27679_11_gram182 box27679_11_gram183
private theorem box27679_11_gram181_checked : box27679_11_gram181.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram177_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram181_run box27679_11_gram181_left_eq box27679_11_gram181_right_eq box27679_11_gram182_checked box27679_11_gram183_checked

def box27679_11_gram177 : Tree 12 := .split 3 0x327070417031 3 4 (151142998268778) box27679_11_gram178 box27679_11_gram181
private theorem box27679_11_gram177_checked : box27679_11_gram177.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram176_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram177_run box27679_11_gram177_left_eq box27679_11_gram177_right_eq box27679_11_gram178_checked box27679_11_gram181_checked

private def box27679_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram176_right.bind (run row27679Orientation.signs 3 0x7653b7417031))).map Grid.toRows)
private def box27679_11_gram184_run0 : Option (Grid 12) := box27679_11_gram184_run0Rows.map Grid.ofRows
private theorem box27679_11_gram184_run0_eq : (box27679_11_gram176_right.bind (run row27679Orientation.signs 3 0x7653b7417031)) = box27679_11_gram184_run0 := by decide +kernel

private theorem box27679_11_gram184_run : box27679_11_gram176_right.bind (run row27679Orientation.signs 3 0x7653b7417031) = box27679_11_gram184_run0 :=
  box27679_11_gram184_run0_eq

private def box27679_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram184_run0 0 0 3 4 (151142998268778) false).map Grid.toRows)
private def box27679_11_gram184_left : Option (Grid 12) := box27679_11_gram184_leftRows.map Grid.ofRows
private theorem box27679_11_gram184_left_eq : splitChild? row27679Orientation.signs box27679_11_gram184_run0 0 0 3 4 (151142998268778) false = box27679_11_gram184_left := by decide +kernel

private def box27679_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram184_run0 0 0 3 4 (151142998268778) true).map Grid.toRows)
private def box27679_11_gram184_right : Option (Grid 12) := box27679_11_gram184_rightRows.map Grid.ofRows
private theorem box27679_11_gram184_right_eq : splitChild? row27679Orientation.signs box27679_11_gram184_run0 0 0 3 4 (151142998268778) true = box27679_11_gram184_right := by decide +kernel

private def box27679_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram184_left.bind (run row27679Orientation.signs 17 0x5341547175a3a387a897a39798719741327081938173984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram185_run0 : Option (Grid 12) := box27679_11_gram185_run0Rows.map Grid.ofRows
private theorem box27679_11_gram185_run0_eq : (box27679_11_gram184_left.bind (run row27679Orientation.signs 17 0x5341547175a3a387a897a39798719741327081938173984391439043734170414031)) = box27679_11_gram185_run0 := by decide +kernel

private theorem box27679_11_gram185_run : box27679_11_gram184_left.bind (run row27679Orientation.signs 17 0x5341547175a3a387a897a39798719741327081938173984391439043734170414031) = box27679_11_gram185_run0 :=
  box27679_11_gram185_run0_eq

private def box27679_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram185_run0 0 0 1 7 (-84514866406509) false).map Grid.toRows)
private def box27679_11_gram185_left : Option (Grid 12) := box27679_11_gram185_leftRows.map Grid.ofRows
private theorem box27679_11_gram185_left_eq : splitChild? row27679Orientation.signs box27679_11_gram185_run0 0 0 1 7 (-84514866406509) false = box27679_11_gram185_left := by decide +kernel

private def box27679_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram185_run0 0 0 1 7 (-84514866406509) true).map Grid.toRows)
private def box27679_11_gram185_right : Option (Grid 12) := box27679_11_gram185_rightRows.map Grid.ofRows
private theorem box27679_11_gram185_right_eq : splitChild? row27679Orientation.signs box27679_11_gram185_run0 0 0 1 7 (-84514866406509) true = box27679_11_gram185_right := by decide +kernel

private def box27679_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram185_left.bind (run row27679Orientation.signs 32 0x217575a352a3a2732153a352537153a7a2877596529652737632a87195718261862186b963b96197a387759661a575a3b673a673827321737632b78192703270b398a897a397a387a187a895a97398738173987195718571974173417041))).map Grid.toRows)
private def box27679_11_gram186_run0 : Option (Grid 12) := box27679_11_gram186_run0Rows.map Grid.ofRows
private theorem box27679_11_gram186_run0_eq : (box27679_11_gram185_left.bind (run row27679Orientation.signs 32 0x217575a352a3a2732153a352537153a7a2877596529652737632a87195718261862186b963b96197a387759661a575a3b673a673827321737632b78192703270b398a897a397a387a187a895a97398738173987195718571974173417041)) = box27679_11_gram186_run0 := by decide +kernel

private def box27679_11_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram186_run0.bind (run row27679Orientation.signs 15 0x217575a352a3a2732153a352537153a7a2877596529652737632a8719571))).map Grid.toRows)
private def box27679_11_gram186_run32 : Option (Grid 12) := box27679_11_gram186_run32Rows.map Grid.ofRows
private theorem box27679_11_gram186_run32_eq : (box27679_11_gram186_run0.bind (run row27679Orientation.signs 15 0x217575a352a3a2732153a352537153a7a2877596529652737632a8719571)) = box27679_11_gram186_run32 := by decide +kernel

private theorem box27679_11_gram186_run : box27679_11_gram185_left.bind (run row27679Orientation.signs 47 0x217575a352a3a2732153a352537153a7a2877596529652737632a87195718261862186b963b96197a387759661a575a3b673a673827321737632b78192703270b398a897a397a387a187a895a97398738173987195718571974173417041) = box27679_11_gram186_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x217575a352a3a2732153a352537153a7a2877596529652737632a87195718261862186b963b96197a387759661a575a3b673a673827321737632b78192703270b398a897a397a387a187a895a97398738173987195718571974173417041 box27679_11_gram186_run0_eq (box27679_11_gram186_run32_eq)

def box27679_11_gram186 : Tree 12 := .close 47 0x217575a352a3a2732153a352537153a7a2877596529652737632a87195718261862186b963b96197a387759661a575a3b673a673827321737632b78192703270b398a897a397a387a187a895a97398738173987195718571974173417041
private theorem box27679_11_gram186_checked : box27679_11_gram186.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram185_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram186_run (by decide +kernel)

private def box27679_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram185_right.bind (run row27679Orientation.signs 32 0x7541543153a77596a37575a3a3529571a3715371a387a18775965296a16575a352a3a673a27376329571534192703270a897a3976197a387a89575a3a973987376329871957185715471974173417041))).map Grid.toRows)
private def box27679_11_gram187_run0 : Option (Grid 12) := box27679_11_gram187_run0Rows.map Grid.ofRows
private theorem box27679_11_gram187_run0_eq : (box27679_11_gram185_right.bind (run row27679Orientation.signs 32 0x7541543153a77596a37575a3a3529571a3715371a387a18775965296a16575a352a3a673a27376329571534192703270a897a3976197a387a89575a3a973987376329871957185715471974173417041)) = box27679_11_gram187_run0 := by decide +kernel

private def box27679_11_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram187_run0.bind (run row27679Orientation.signs 8 0x7541543153a77596a37575a3a3529571))).map Grid.toRows)
private def box27679_11_gram187_run32 : Option (Grid 12) := box27679_11_gram187_run32Rows.map Grid.ofRows
private theorem box27679_11_gram187_run32_eq : (box27679_11_gram187_run0.bind (run row27679Orientation.signs 8 0x7541543153a77596a37575a3a3529571)) = box27679_11_gram187_run32 := by decide +kernel

private theorem box27679_11_gram187_run : box27679_11_gram185_right.bind (run row27679Orientation.signs 40 0x7541543153a77596a37575a3a3529571a3715371a387a18775965296a16575a352a3a673a27376329571534192703270a897a3976197a387a89575a3a973987376329871957185715471974173417041) = box27679_11_gram187_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x7541543153a77596a37575a3a3529571a3715371a387a18775965296a16575a352a3a673a27376329571534192703270a897a3976197a387a89575a3a973987376329871957185715471974173417041 box27679_11_gram187_run0_eq (box27679_11_gram187_run32_eq)

def box27679_11_gram187 : Tree 12 := .close 40 0x7541543153a77596a37575a3a3529571a3715371a387a18775965296a16575a352a3a673a27376329571534192703270a897a3976197a387a89575a3a973987376329871957185715471974173417041
private theorem box27679_11_gram187_checked : box27679_11_gram187.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram185_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram187_run (by decide +kernel)

def box27679_11_gram185 : Tree 12 := .split 17 0x5341547175a3a387a897a39798719741327081938173984391439043734170414031 1 7 (-84514866406509) box27679_11_gram186 box27679_11_gram187
private theorem box27679_11_gram185_checked : box27679_11_gram185.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram184_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram185_run box27679_11_gram185_left_eq box27679_11_gram185_right_eq box27679_11_gram186_checked box27679_11_gram187_checked

private def box27679_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram184_right.bind (run row27679Orientation.signs 18 0x75a3a387b781a897a397b1849871847197413270b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram188_run0 : Option (Grid 12) := box27679_11_gram188_run0Rows.map Grid.ofRows
private theorem box27679_11_gram188_run0_eq : (box27679_11_gram184_right.bind (run row27679Orientation.signs 18 0x75a3a387b781a897a397b1849871847197413270b1938193984391439043734170414031)) = box27679_11_gram188_run0 := by decide +kernel

private theorem box27679_11_gram188_run : box27679_11_gram184_right.bind (run row27679Orientation.signs 18 0x75a3a387b781a897a397b1849871847197413270b1938193984391439043734170414031) = box27679_11_gram188_run0 :=
  box27679_11_gram188_run0_eq

private def box27679_11_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram188_run0 0 0 1 7 (-84514866406509) false).map Grid.toRows)
private def box27679_11_gram188_left : Option (Grid 12) := box27679_11_gram188_leftRows.map Grid.ofRows
private theorem box27679_11_gram188_left_eq : splitChild? row27679Orientation.signs box27679_11_gram188_run0 0 0 1 7 (-84514866406509) false = box27679_11_gram188_left := by decide +kernel

private def box27679_11_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram188_run0 0 0 1 7 (-84514866406509) true).map Grid.toRows)
private def box27679_11_gram188_right : Option (Grid 12) := box27679_11_gram188_rightRows.map Grid.ofRows
private theorem box27679_11_gram188_right_eq : splitChild? row27679Orientation.signs box27679_11_gram188_run0 0 0 1 7 (-84514866406509) true = box27679_11_gram188_right := by decide +kernel

private def box27679_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram188_left.bind (run row27679Orientation.signs 32 0x40939072926161a521a5926552a3a673a2739571a37153716197a387a18775965296a895a16575a3a9739873a67376329871957185719270327085baa897a3976197a387759675a38173217376329871b5719571974173417041))).map Grid.toRows)
private def box27679_11_gram189_run0 : Option (Grid 12) := box27679_11_gram189_run0Rows.map Grid.ofRows
private theorem box27679_11_gram189_run0_eq : (box27679_11_gram188_left.bind (run row27679Orientation.signs 32 0x40939072926161a521a5926552a3a673a2739571a37153716197a387a18775965296a895a16575a3a9739873a67376329871957185719270327085baa897a3976197a387759675a38173217376329871b5719571974173417041)) = box27679_11_gram189_run0 := by decide +kernel

private def box27679_11_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram189_run0.bind (run row27679Orientation.signs 13 0x40939072926161a521a5926552a3a673a2739571a37153716197))).map Grid.toRows)
private def box27679_11_gram189_run32 : Option (Grid 12) := box27679_11_gram189_run32Rows.map Grid.ofRows
private theorem box27679_11_gram189_run32_eq : (box27679_11_gram189_run0.bind (run row27679Orientation.signs 13 0x40939072926161a521a5926552a3a673a2739571a37153716197)) = box27679_11_gram189_run32 := by decide +kernel

private theorem box27679_11_gram189_run : box27679_11_gram188_left.bind (run row27679Orientation.signs 45 0x40939072926161a521a5926552a3a673a2739571a37153716197a387a18775965296a895a16575a3a9739873a67376329871957185719270327085baa897a3976197a387759675a38173217376329871b5719571974173417041) = box27679_11_gram189_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x40939072926161a521a5926552a3a673a2739571a37153716197a387a18775965296a895a16575a3a9739873a67376329871957185719270327085baa897a3976197a387759675a38173217376329871b5719571974173417041 box27679_11_gram189_run0_eq (box27679_11_gram189_run32_eq)

def box27679_11_gram189 : Tree 12 := .close 45 0x40939072926161a521a5926552a3a673a2739571a37153716197a387a18775965296a895a16575a3a9739873a67376329871957185719270327085baa897a3976197a387759675a38173217376329871b5719571974173417041
private theorem box27679_11_gram189_checked : box27679_11_gram189.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram188_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram189_run (by decide +kernel)

private def box27679_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram188_right.bind (run row27679Orientation.signs 32 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a3715371a387a18775965296a895a16575a3a973a67376329871857153419270327085baa897a3976197a38775968173217376329871b57195715471974173417041))).map Grid.toRows)
private def box27679_11_gram190_run0 : Option (Grid 12) := box27679_11_gram190_run0Rows.map Grid.ofRows
private theorem box27679_11_gram190_run0_eq : (box27679_11_gram188_right.bind (run row27679Orientation.signs 32 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a3715371a387a18775965296a895a16575a3a973a67376329871857153419270327085baa897a3976197a38775968173217376329871b57195715471974173417041)) = box27679_11_gram190_run0 := by decide +kernel

private def box27679_11_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram190_run0.bind (run row27679Orientation.signs 21 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a371))).map Grid.toRows)
private def box27679_11_gram190_run32 : Option (Grid 12) := box27679_11_gram190_run32Rows.map Grid.ofRows
private theorem box27679_11_gram190_run32_eq : (box27679_11_gram190_run0.bind (run row27679Orientation.signs 21 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a371)) = box27679_11_gram190_run32 := by decide +kernel

private theorem box27679_11_gram190_run : box27679_11_gram188_right.bind (run row27679Orientation.signs 53 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a3715371a387a18775965296a895a16575a3a973a67376329871857153419270327085baa897a3976197a38775968173217376329871b57195715471974173417041) = box27679_11_gram190_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a3715371a387a18775965296a895a16575a3a973a67376329871857153419270327085baa897a3976197a38775968173217376329871b57195715471974173417041 box27679_11_gram190_run0_eq (box27679_11_gram190_run32_eq)

def box27679_11_gram190 : Tree 12 := .close 53 0x765175415431762153a76197a38775962196957661a521a57695926575a352a3a673a273a8719571a3715371a387a18775965296a895a16575a3a973a67376329871857153419270327085baa897a3976197a38775968173217376329871b57195715471974173417041
private theorem box27679_11_gram190_checked : box27679_11_gram190.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram188_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram190_run (by decide +kernel)

def box27679_11_gram188 : Tree 12 := .split 18 0x75a3a387b781a897a397b1849871847197413270b1938193984391439043734170414031 1 7 (-84514866406509) box27679_11_gram189 box27679_11_gram190
private theorem box27679_11_gram188_checked : box27679_11_gram188.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram184_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram188_run box27679_11_gram188_left_eq box27679_11_gram188_right_eq box27679_11_gram189_checked box27679_11_gram190_checked

def box27679_11_gram184 : Tree 12 := .split 3 0x7653b7417031 3 4 (151142998268778) box27679_11_gram185 box27679_11_gram188
private theorem box27679_11_gram184_checked : box27679_11_gram184.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram176_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram184_run box27679_11_gram184_left_eq box27679_11_gram184_right_eq box27679_11_gram185_checked box27679_11_gram188_checked

def box27679_11_gram176 : Tree 12 := .split 2 0x73414031 1 7 (-89054781483540) box27679_11_gram177 box27679_11_gram184
theorem box27679_11_gram176_checked : box27679_11_gram176.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram175_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram176_run box27679_11_gram176_left_eq box27679_11_gram176_right_eq box27679_11_gram177_checked box27679_11_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
