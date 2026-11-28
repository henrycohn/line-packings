module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram938_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram939_run0 : Option (Grid 12) := box27686_18_gram939_run0Rows.map Grid.ofRows
private theorem box27686_18_gram939_run0_eq : (box27686_18_gram938_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram939_run0 := by decide +kernel

private theorem box27686_18_gram939_run : box27686_18_gram938_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram939_run0 :=
  box27686_18_gram939_run0_eq

private def box27686_18_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram939_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram939_left : Option (Grid 12) := box27686_18_gram939_leftRows.map Grid.ofRows
private theorem box27686_18_gram939_left_eq : splitChild? row27686Orientation.signs box27686_18_gram939_run0 0 0 1 10 (92309950884086) false = box27686_18_gram939_left := by decide +kernel

private def box27686_18_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram939_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram939_right : Option (Grid 12) := box27686_18_gram939_rightRows.map Grid.ofRows
private theorem box27686_18_gram939_right_eq : splitChild? row27686Orientation.signs box27686_18_gram939_run0 0 0 1 10 (92309950884086) true = box27686_18_gram939_right := by decide +kernel

private def box27686_18_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram939_left.bind (run row27686Orientation.signs 32 0xa871873171848174817387a1847184909840819391738173807387a14081847187418490984084a7917497838173807387a1a4814081873184a0849098408193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471))).map Grid.toRows)
private def box27686_18_gram940_run0 : Option (Grid 12) := box27686_18_gram940_run0Rows.map Grid.ofRows
private theorem box27686_18_gram940_run0_eq : (box27686_18_gram939_left.bind (run row27686Orientation.signs 32 0xa871873171848174817387a1847184909840819391738173807387a14081847187418490984084a7917497838173807387a1a4814081873184a0849098408193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471)) = box27686_18_gram940_run0 := by decide +kernel

private def box27686_18_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram940_run0.bind (run row27686Orientation.signs 19 0xa871873171848174817387a1847184909840819391738173807387a140818471874184909840))).map Grid.toRows)
private def box27686_18_gram940_run32 : Option (Grid 12) := box27686_18_gram940_run32Rows.map Grid.ofRows
private theorem box27686_18_gram940_run32_eq : (box27686_18_gram940_run0.bind (run row27686Orientation.signs 19 0xa871873171848174817387a1847184909840819391738173807387a140818471874184909840)) = box27686_18_gram940_run32 := by decide +kernel

private theorem box27686_18_gram940_run : box27686_18_gram939_left.bind (run row27686Orientation.signs 51 0xa871873171848174817387a1847184909840819391738173807387a14081847187418490984084a7917497838173807387a1a4814081873184a0849098408193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471) = box27686_18_gram940_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa871873171848174817387a1847184909840819391738173807387a14081847187418490984084a7917497838173807387a1a4814081873184a0849098408193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471 box27686_18_gram940_run0_eq (box27686_18_gram940_run32_eq)

def box27686_18_gram940 : Tree 12 := .close 51 0xa871873171848174817387a1847184909840819391738173807387a14081847187418490984084a7917497838173807387a1a4814081873184a0849098408193a081408184a084909180917497838173807387a1a081a051983081738073507387a175a1a471
private theorem box27686_18_gram940_checked : box27686_18_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram939_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram940_run (by decide +kernel)

private def box27686_18_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram939_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_18_gram941_run0 : Option (Grid 12) := box27686_18_gram941_run0Rows.map Grid.ofRows
private theorem box27686_18_gram941_run0_eq : (box27686_18_gram939_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_18_gram941_run0 := by decide +kernel

private theorem box27686_18_gram941_run : box27686_18_gram939_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_18_gram941_run0 :=
  box27686_18_gram941_run0_eq

private def box27686_18_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram941_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram941_left : Option (Grid 12) := box27686_18_gram941_leftRows.map Grid.ofRows
private theorem box27686_18_gram941_left_eq : splitChild? row27686Orientation.signs box27686_18_gram941_run0 0 0 3 7 (100117796505132) false = box27686_18_gram941_left := by decide +kernel

private def box27686_18_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram941_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram941_right : Option (Grid 12) := box27686_18_gram941_rightRows.map Grid.ofRows
private theorem box27686_18_gram941_right_eq : splitChild? row27686Orientation.signs box27686_18_gram941_run0 0 0 3 7 (100117796505132) true = box27686_18_gram941_right := by decide +kernel

private def box27686_18_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram941_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_18_gram942_run0 : Option (Grid 12) := box27686_18_gram942_run0Rows.map Grid.ofRows
private theorem box27686_18_gram942_run0_eq : (box27686_18_gram941_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_18_gram942_run0 := by decide +kernel

private theorem box27686_18_gram942_run : box27686_18_gram941_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_18_gram942_run0 :=
  box27686_18_gram942_run0_eq

private def box27686_18_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram942_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram942_left : Option (Grid 12) := box27686_18_gram942_leftRows.map Grid.ofRows
private theorem box27686_18_gram942_left_eq : splitChild? row27686Orientation.signs box27686_18_gram942_run0 0 0 1 10 (103808708221115) false = box27686_18_gram942_left := by decide +kernel

private def box27686_18_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram942_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram942_right : Option (Grid 12) := box27686_18_gram942_rightRows.map Grid.ofRows
private theorem box27686_18_gram942_right_eq : splitChild? row27686Orientation.signs box27686_18_gram942_run0 0 0 1 10 (103808708221115) true = box27686_18_gram942_right := by decide +kernel

private def box27686_18_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram942_left.bind (run row27686Orientation.signs 24 0x987197417194917497839183817387a1873181939173984091749783408184a084909830807387a187a3a073a471a371))).map Grid.toRows)
private def box27686_18_gram943_run0 : Option (Grid 12) := box27686_18_gram943_run0Rows.map Grid.ofRows
private theorem box27686_18_gram943_run0_eq : (box27686_18_gram942_left.bind (run row27686Orientation.signs 24 0x987197417194917497839183817387a1873181939173984091749783408184a084909830807387a187a3a073a471a371)) = box27686_18_gram943_run0 := by decide +kernel

private theorem box27686_18_gram943_run : box27686_18_gram942_left.bind (run row27686Orientation.signs 24 0x987197417194917497839183817387a1873181939173984091749783408184a084909830807387a187a3a073a471a371) = box27686_18_gram943_run0 :=
  box27686_18_gram943_run0_eq

def box27686_18_gram943 : Tree 12 := .close 24 0x987197417194917497839183817387a1873181939173984091749783408184a084909830807387a187a3a073a471a371
private theorem box27686_18_gram943_checked : box27686_18_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram943_run (by decide +kernel)

private def box27686_18_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram942_right.bind (run row27686Orientation.signs 32 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b1838173807387a187318490b3988193917340819840917497838273807387a184a181939174978387a1819391739174978384a084909830807387a187a3a073a471a371a051))).map Grid.toRows)
private def box27686_18_gram944_run0 : Option (Grid 12) := box27686_18_gram944_run0Rows.map Grid.ofRows
private theorem box27686_18_gram944_run0_eq : (box27686_18_gram942_right.bind (run row27686Orientation.signs 32 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b1838173807387a187318490b3988193917340819840917497838273807387a184a181939174978387a1819391739174978384a084909830807387a187a3a073a471a371a051)) = box27686_18_gram944_run0 := by decide +kernel

private def box27686_18_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram944_run0.bind (run row27686Orientation.signs 26 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b18381738073))).map Grid.toRows)
private def box27686_18_gram944_run32 : Option (Grid 12) := box27686_18_gram944_run32Rows.map Grid.ofRows
private theorem box27686_18_gram944_run32_eq : (box27686_18_gram944_run0.bind (run row27686Orientation.signs 26 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b18381738073)) = box27686_18_gram944_run32 := by decide +kernel

private theorem box27686_18_gram944_run : box27686_18_gram942_right.bind (run row27686Orientation.signs 58 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b1838173807387a187318490b3988193917340819840917497838273807387a184a181939174978387a1819391739174978384a084909830807387a187a3a073a471a371a051) = box27686_18_gram944_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b1838173807387a187318490b3988193917340819840917497838273807387a184a181939174978387a1819391739174978384a084909830807387a187a3a073a471a371a051 box27686_18_gram944_run0_eq (box27686_18_gram944_run32_eq)

def box27686_18_gram944 : Tree 12 := .close 58 0x52b6527375a1b28182712180327082a7b597b197719470948193917375a1b781957197317194b1849174b7939783b1838173807387a187318490b3988193917340819840917497838273807387a184a181939174978387a1819391739174978384a084909830807387a187a3a073a471a371a051
private theorem box27686_18_gram944_checked : box27686_18_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram944_run (by decide +kernel)

def box27686_18_gram942 : Tree 12 := .split 2 0x50737031 1 10 (103808708221115) box27686_18_gram943 box27686_18_gram944
private theorem box27686_18_gram942_checked : box27686_18_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram941_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram942_run box27686_18_gram942_left_eq box27686_18_gram942_right_eq box27686_18_gram943_checked box27686_18_gram944_checked

private def box27686_18_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram941_right.bind (run row27686Orientation.signs 5 0x9230a273a37132718731))).map Grid.toRows)
private def box27686_18_gram945_run0 : Option (Grid 12) := box27686_18_gram945_run0Rows.map Grid.ofRows
private theorem box27686_18_gram945_run0_eq : (box27686_18_gram941_right.bind (run row27686Orientation.signs 5 0x9230a273a37132718731)) = box27686_18_gram945_run0 := by decide +kernel

private theorem box27686_18_gram945_run : box27686_18_gram941_right.bind (run row27686Orientation.signs 5 0x9230a273a37132718731) = box27686_18_gram945_run0 :=
  box27686_18_gram945_run0_eq

private def box27686_18_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram945_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram945_left : Option (Grid 12) := box27686_18_gram945_leftRows.map Grid.ofRows
private theorem box27686_18_gram945_left_eq : splitChild? row27686Orientation.signs box27686_18_gram945_run0 0 0 1 10 (103808708221115) false = box27686_18_gram945_left := by decide +kernel

private def box27686_18_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram945_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram945_right : Option (Grid 12) := box27686_18_gram945_rightRows.map Grid.ofRows
private theorem box27686_18_gram945_right_eq : splitChild? row27686Orientation.signs box27686_18_gram945_run0 0 0 1 10 (103808708221115) true = box27686_18_gram945_right := by decide +kernel

private def box27686_18_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram945_left.bind (run row27686Orientation.signs 16 0x917497839183817387a18731819391809174978381739830807387a187a3a371))).map Grid.toRows)
private def box27686_18_gram946_run0 : Option (Grid 12) := box27686_18_gram946_run0Rows.map Grid.ofRows
private theorem box27686_18_gram946_run0_eq : (box27686_18_gram945_left.bind (run row27686Orientation.signs 16 0x917497839183817387a18731819391809174978381739830807387a187a3a371)) = box27686_18_gram946_run0 := by decide +kernel

private theorem box27686_18_gram946_run : box27686_18_gram945_left.bind (run row27686Orientation.signs 16 0x917497839183817387a18731819391809174978381739830807387a187a3a371) = box27686_18_gram946_run0 :=
  box27686_18_gram946_run0_eq

def box27686_18_gram946 : Tree 12 := .close 16 0x917497839183817387a18731819391809174978381739830807387a187a3a371
private theorem box27686_18_gram946_checked : box27686_18_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram946_run (by decide +kernel)

private def box27686_18_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram945_right.bind (run row27686Orientation.signs 4 0x2130a051a9415073))).map Grid.toRows)
private def box27686_18_gram947_run0 : Option (Grid 12) := box27686_18_gram947_run0Rows.map Grid.ofRows
private theorem box27686_18_gram947_run0_eq : (box27686_18_gram945_right.bind (run row27686Orientation.signs 4 0x2130a051a9415073)) = box27686_18_gram947_run0 := by decide +kernel

private theorem box27686_18_gram947_run : box27686_18_gram945_right.bind (run row27686Orientation.signs 4 0x2130a051a9415073) = box27686_18_gram947_run0 :=
  box27686_18_gram947_run0_eq

private def box27686_18_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram947_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram947_left : Option (Grid 12) := box27686_18_gram947_leftRows.map Grid.ofRows
private theorem box27686_18_gram947_left_eq : splitChild? row27686Orientation.signs box27686_18_gram947_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram947_left := by decide +kernel

private def box27686_18_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram947_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram947_right : Option (Grid 12) := box27686_18_gram947_rightRows.map Grid.ofRows
private theorem box27686_18_gram947_right_eq : splitChild? row27686Orientation.signs box27686_18_gram947_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram947_right := by decide +kernel

private def box27686_18_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram947_left.bind (run row27686Orientation.signs 24 0x10a881948094a08481939173903184a08490917497838073914387a1403198a0a94087a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram948_run0 : Option (Grid 12) := box27686_18_gram948_run0Rows.map Grid.ofRows
private theorem box27686_18_gram948_run0_eq : (box27686_18_gram947_left.bind (run row27686Orientation.signs 24 0x10a881948094a08481939173903184a08490917497838073914387a1403198a0a94087a3a0738073a471a37143717031)) = box27686_18_gram948_run0 := by decide +kernel

private theorem box27686_18_gram948_run : box27686_18_gram947_left.bind (run row27686Orientation.signs 24 0x10a881948094a08481939173903184a08490917497838073914387a1403198a0a94087a3a0738073a471a37143717031) = box27686_18_gram948_run0 :=
  box27686_18_gram948_run0_eq

def box27686_18_gram948 : Tree 12 := .close 24 0x10a881948094a08481939173903184a08490917497838073914387a1403198a0a94087a3a0738073a471a37143717031
private theorem box27686_18_gram948_checked : box27686_18_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram947_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram948_run (by decide +kernel)

private def box27686_18_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram947_right.bind (run row27686Orientation.signs 26 0xa27121a0a27121a0a271a051503198a021a087a154715371a271403121a03270a94087a380a3a07375a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_18_gram949_run0 : Option (Grid 12) := box27686_18_gram949_run0Rows.map Grid.ofRows
private theorem box27686_18_gram949_run0_eq : (box27686_18_gram947_right.bind (run row27686Orientation.signs 26 0xa27121a0a27121a0a271a051503198a021a087a154715371a271403121a03270a94087a380a3a07375a1a471a3714371a2717031)) = box27686_18_gram949_run0 := by decide +kernel

private theorem box27686_18_gram949_run : box27686_18_gram947_right.bind (run row27686Orientation.signs 26 0xa27121a0a27121a0a271a051503198a021a087a154715371a271403121a03270a94087a380a3a07375a1a471a3714371a2717031) = box27686_18_gram949_run0 :=
  box27686_18_gram949_run0_eq

private def box27686_18_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram949_run0 0 0 3 7 (106072225824534) false).map Grid.toRows)
private def box27686_18_gram949_left : Option (Grid 12) := box27686_18_gram949_leftRows.map Grid.ofRows
private theorem box27686_18_gram949_left_eq : splitChild? row27686Orientation.signs box27686_18_gram949_run0 0 0 3 7 (106072225824534) false = box27686_18_gram949_left := by decide +kernel

private def box27686_18_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram949_run0 0 0 3 7 (106072225824534) true).map Grid.toRows)
private def box27686_18_gram949_right : Option (Grid 12) := box27686_18_gram949_rightRows.map Grid.ofRows
private theorem box27686_18_gram949_right_eq : splitChild? row27686Orientation.signs box27686_18_gram949_run0 0 0 3 7 (106072225824534) true = box27686_18_gram949_right := by decide +kernel

private def box27686_18_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731b39891748193978391738173b79287a1973192a0a9409840917484938193978352738173807387a1403184a043a791748193a983978380739143a37143717031))).map Grid.toRows)
private def box27686_18_gram950_run0 : Option (Grid 12) := box27686_18_gram950_run0Rows.map Grid.ofRows
private theorem box27686_18_gram950_run0_eq : (box27686_18_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731b39891748193978391738173b79287a1973192a0a9409840917484938193978352738173807387a1403184a043a791748193a983978380739143a37143717031)) = box27686_18_gram950_run0 := by decide +kernel

private def box27686_18_gram950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram950_run0.bind (run row27686Orientation.signs 22 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731))).map Grid.toRows)
private def box27686_18_gram950_run32 : Option (Grid 12) := box27686_18_gram950_run32Rows.map Grid.ofRows
private theorem box27686_18_gram950_run32_eq : (box27686_18_gram950_run0.bind (run row27686Orientation.signs 22 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731)) = box27686_18_gram950_run32 := by decide +kernel

private theorem box27686_18_gram950_run : box27686_18_gram949_left.bind (run row27686Orientation.signs 54 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731b39891748193978391738173b79287a1973192a0a9409840917484938193978352738173807387a1403184a043a791748193a983978380739143a37143717031) = box27686_18_gram950_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731b39891748193978391738173b79287a1973192a0a9409840917484938193978352738173807387a1403184a043a791748193a983978380739143a37143717031 box27686_18_gram950_run0_eq (box27686_18_gram950_run32_eq)

def box27686_18_gram950 : Tree 12 := .close 54 0x52b6b265b562b2812180b19882a7b597b1979174b793b19381939783827391738173807387a1957197318731b39891748193978391738173b79287a1973192a0a9409840917484938193978352738173807387a1403184a043a791748193a983978380739143a37143717031
private theorem box27686_18_gram950_checked : box27686_18_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram949_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram950_run (by decide +kernel)

private def box27686_18_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram949_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840917481939783817380739753954391437692615287a152a1a2719541403184a092a021a08490a980327043a79174978352738173a0738073a371537132717031))).map Grid.toRows)
private def box27686_18_gram951_run0 : Option (Grid 12) := box27686_18_gram951_run0Rows.map Grid.ofRows
private theorem box27686_18_gram951_run0_eq : (box27686_18_gram949_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840917481939783817380739753954391437692615287a152a1a2719541403184a092a021a08490a980327043a79174978352738173a0738073a371537132717031)) = box27686_18_gram951_run0 := by decide +kernel

private def box27686_18_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram951_run0.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840))).map Grid.toRows)
private def box27686_18_gram951_run32 : Option (Grid 12) := box27686_18_gram951_run32Rows.map Grid.ofRows
private theorem box27686_18_gram951_run32_eq : (box27686_18_gram951_run0.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840)) = box27686_18_gram951_run32 := by decide +kernel

private def box27686_18_gram951_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram951_run32.bind (run row27686Orientation.signs 6 0x21656182826186b996b861a5))).map Grid.toRows)
private def box27686_18_gram951_run64 : Option (Grid 12) := box27686_18_gram951_run64Rows.map Grid.ofRows
private theorem box27686_18_gram951_run64_eq : (box27686_18_gram951_run32.bind (run row27686Orientation.signs 6 0x21656182826186b996b861a5)) = box27686_18_gram951_run64 := by decide +kernel

private theorem box27686_18_gram951_run : box27686_18_gram949_right.bind (run row27686Orientation.signs 70 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840917481939783817380739753954391437692615287a152a1a2719541403184a092a021a08490a980327043a79174978352738173a0738073a371537132717031) = box27686_18_gram951_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840917481939783817380739753954391437692615287a152a1a2719541403184a092a021a08490a980327043a79174978352738173a0738073a371537132717031 box27686_18_gram951_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840 box27686_18_gram951_run32_eq (box27686_18_gram951_run64_eq))

def box27686_18_gram951 : Tree 12 := .close 70 0x21656182826186b996b861a581938273967287a19731a621862192a021a0a980984086b996b861a5917481939783827381738073967287a1a271a621862184a092a082a021a08490a9809840917481939783817380739753954391437692615287a152a1a2719541403184a092a021a08490a980327043a79174978352738173a0738073a371537132717031
private theorem box27686_18_gram951_checked : box27686_18_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram949_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram951_run (by decide +kernel)

def box27686_18_gram949 : Tree 12 := .split 26 0xa27121a0a27121a0a271a051503198a021a087a154715371a271403121a03270a94087a380a3a07375a1a471a3714371a2717031 3 7 (106072225824534) box27686_18_gram950 box27686_18_gram951
private theorem box27686_18_gram949_checked : box27686_18_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram947_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram949_run box27686_18_gram949_left_eq box27686_18_gram949_right_eq box27686_18_gram950_checked box27686_18_gram951_checked

def box27686_18_gram947 : Tree 12 := .split 4 0x2130a051a9415073 1 7 (-57813678873001) box27686_18_gram948 box27686_18_gram949
private theorem box27686_18_gram947_checked : box27686_18_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram945_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram947_run box27686_18_gram947_left_eq box27686_18_gram947_right_eq box27686_18_gram948_checked box27686_18_gram949_checked

def box27686_18_gram945 : Tree 12 := .split 5 0x9230a273a37132718731 1 10 (103808708221115) box27686_18_gram946 box27686_18_gram947
private theorem box27686_18_gram945_checked : box27686_18_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram941_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram945_run box27686_18_gram945_left_eq box27686_18_gram945_right_eq box27686_18_gram946_checked box27686_18_gram947_checked

def box27686_18_gram941 : Tree 12 := .split 1 0x75a1 3 7 (100117796505132) box27686_18_gram942 box27686_18_gram945
private theorem box27686_18_gram941_checked : box27686_18_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram939_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram941_run box27686_18_gram941_left_eq box27686_18_gram941_right_eq box27686_18_gram942_checked box27686_18_gram945_checked

def box27686_18_gram939 : Tree 12 := .split 1 0x7031 1 10 (92309950884086) box27686_18_gram940 box27686_18_gram941
theorem box27686_18_gram939_checked : box27686_18_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram938_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram939_run box27686_18_gram939_left_eq box27686_18_gram939_right_eq box27686_18_gram940_checked box27686_18_gram941_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
