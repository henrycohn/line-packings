module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box07.Bounds

/-! # Gram checks for row 27923 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_7_gram3_run : box27923_7_gram2_left.bind (run row27923Orientation.signs 0 0x0) = box27923_7_gram2_left :=
  run_from_zero row27923Orientation.signs 0 box27923_7_gram2_left

private def box27923_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram2_left 0 0 1 7 (-67545793703079) false).map Grid.toRows)
private def box27923_7_gram3_left : Option (Grid 12) := box27923_7_gram3_leftRows.map Grid.ofRows
private theorem box27923_7_gram3_left_eq : splitChild? row27923Orientation.signs box27923_7_gram2_left 0 0 1 7 (-67545793703079) false = box27923_7_gram3_left := by decide +kernel

private def box27923_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram2_left 0 0 1 7 (-67545793703079) true).map Grid.toRows)
private def box27923_7_gram3_right : Option (Grid 12) := box27923_7_gram3_rightRows.map Grid.ofRows
private theorem box27923_7_gram3_right_eq : splitChild? row27923Orientation.signs box27923_7_gram2_left 0 0 1 7 (-67545793703079) true = box27923_7_gram3_right := by decide +kernel

private def box27923_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram3_left.bind (run row27923Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27923_7_gram4_run0 : Option (Grid 12) := box27923_7_gram4_run0Rows.map Grid.ofRows
private theorem box27923_7_gram4_run0_eq : (box27923_7_gram3_left.bind (run row27923Orientation.signs 1 0x8271)) = box27923_7_gram4_run0 := by decide +kernel

private theorem box27923_7_gram4_run : box27923_7_gram3_left.bind (run row27923Orientation.signs 1 0x8271) = box27923_7_gram4_run0 :=
  box27923_7_gram4_run0_eq

private def box27923_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram4_run0 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27923_7_gram4_left : Option (Grid 12) := box27923_7_gram4_leftRows.map Grid.ofRows
private theorem box27923_7_gram4_left_eq : splitChild? row27923Orientation.signs box27923_7_gram4_run0 0 0 3 7 (70838004121503) false = box27923_7_gram4_left := by decide +kernel

private def box27923_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram4_run0 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27923_7_gram4_right : Option (Grid 12) := box27923_7_gram4_rightRows.map Grid.ofRows
private theorem box27923_7_gram4_right_eq : splitChild? row27923Orientation.signs box27923_7_gram4_run0 0 0 3 7 (70838004121503) true = box27923_7_gram4_right := by decide +kernel

private def box27923_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram4_left.bind (run row27923Orientation.signs 11 0xb17571b3b783b173b73173b8b38773b5b175b783b753))).map Grid.toRows)
private def box27923_7_gram5_run0 : Option (Grid 12) := box27923_7_gram5_run0Rows.map Grid.ofRows
private theorem box27923_7_gram5_run0_eq : (box27923_7_gram4_left.bind (run row27923Orientation.signs 11 0xb17571b3b783b173b73173b8b38773b5b175b783b753)) = box27923_7_gram5_run0 := by decide +kernel

private theorem box27923_7_gram5_run : box27923_7_gram4_left.bind (run row27923Orientation.signs 11 0xb17571b3b783b173b73173b8b38773b5b175b783b753) = box27923_7_gram5_run0 :=
  box27923_7_gram5_run0_eq

def box27923_7_gram5 : Tree 12 := .close 11 0xb17571b3b783b173b73173b8b38773b5b175b783b753
private theorem box27923_7_gram5_checked : box27923_7_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram5_run (by decide +kernel)

private theorem box27923_7_gram6_run : box27923_7_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_7_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_7_gram4_right

private def box27923_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram4_right 0 0 1 7 (-90745389818229) false).map Grid.toRows)
private def box27923_7_gram6_left : Option (Grid 12) := box27923_7_gram6_leftRows.map Grid.ofRows
private theorem box27923_7_gram6_left_eq : splitChild? row27923Orientation.signs box27923_7_gram4_right 0 0 1 7 (-90745389818229) false = box27923_7_gram6_left := by decide +kernel

private def box27923_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram4_right 0 0 1 7 (-90745389818229) true).map Grid.toRows)
private def box27923_7_gram6_right : Option (Grid 12) := box27923_7_gram6_rightRows.map Grid.ofRows
private theorem box27923_7_gram6_right_eq : splitChild? row27923Orientation.signs box27923_7_gram4_right 0 0 1 7 (-90745389818229) true = box27923_7_gram6_right := by decide +kernel

private def box27923_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram6_left.bind (run row27923Orientation.signs 16 0x5321502132105043213032109283213032102130321021305471437182713271))).map Grid.toRows)
private def box27923_7_gram7_run0 : Option (Grid 12) := box27923_7_gram7_run0Rows.map Grid.ofRows
private theorem box27923_7_gram7_run0_eq : (box27923_7_gram6_left.bind (run row27923Orientation.signs 16 0x5321502132105043213032109283213032102130321021305471437182713271)) = box27923_7_gram7_run0 := by decide +kernel

private theorem box27923_7_gram7_run : box27923_7_gram6_left.bind (run row27923Orientation.signs 16 0x5321502132105043213032109283213032102130321021305471437182713271) = box27923_7_gram7_run0 :=
  box27923_7_gram7_run0_eq

private def box27923_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram7_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27923_7_gram7_left : Option (Grid 12) := box27923_7_gram7_leftRows.map Grid.ofRows
private theorem box27923_7_gram7_left_eq : splitChild? row27923Orientation.signs box27923_7_gram7_run0 0 0 3 7 (93488898500248) false = box27923_7_gram7_left := by decide +kernel

private def box27923_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram7_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27923_7_gram7_right : Option (Grid 12) := box27923_7_gram7_rightRows.map Grid.ofRows
private theorem box27923_7_gram7_right_eq : splitChild? row27923Orientation.signs box27923_7_gram7_run0 0 0 3 7 (93488898500248) true = box27923_7_gram7_right := by decide +kernel

private def box27923_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram7_left.bind (run row27923Orientation.signs 29 0x605250b1b031b175b783b152b231b398b973b152b231b398b175b783b283b9739172b398b9739273b39885b7b7839783b973b073b753b0517031))).map Grid.toRows)
private def box27923_7_gram8_run0 : Option (Grid 12) := box27923_7_gram8_run0Rows.map Grid.ofRows
private theorem box27923_7_gram8_run0_eq : (box27923_7_gram7_left.bind (run row27923Orientation.signs 29 0x605250b1b031b175b783b152b231b398b973b152b231b398b175b783b283b9739172b398b9739273b39885b7b7839783b973b073b753b0517031)) = box27923_7_gram8_run0 := by decide +kernel

private theorem box27923_7_gram8_run : box27923_7_gram7_left.bind (run row27923Orientation.signs 29 0x605250b1b031b175b783b152b231b398b973b152b231b398b175b783b283b9739172b398b9739273b39885b7b7839783b973b073b753b0517031) = box27923_7_gram8_run0 :=
  box27923_7_gram8_run0_eq

private def box27923_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram8_run0 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27923_7_gram8_left : Option (Grid 12) := box27923_7_gram8_leftRows.map Grid.ofRows
private theorem box27923_7_gram8_left_eq : splitChild? row27923Orientation.signs box27923_7_gram8_run0 0 0 1 7 (-102345187875804) false = box27923_7_gram8_left := by decide +kernel

private def box27923_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram8_run0 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27923_7_gram8_right : Option (Grid 12) := box27923_7_gram8_rightRows.map Grid.ofRows
private theorem box27923_7_gram8_right_eq : splitChild? row27923Orientation.signs box27923_7_gram8_run0 0 0 1 7 (-102345187875804) true = box27923_7_gram8_right := by decide +kernel

private def box27923_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram8_left.bind (run row27923Orientation.signs 32 0x926596a465b364b3b48395739653b45365b263b2635232b15271b231b32153219650945043502130321095b843b8b475b17565b3b28321739073504365b26352b1527032857154714371827152713271b23170316320))).map Grid.toRows)
private def box27923_7_gram9_run0 : Option (Grid 12) := box27923_7_gram9_run0Rows.map Grid.ofRows
private theorem box27923_7_gram9_run0_eq : (box27923_7_gram8_left.bind (run row27923Orientation.signs 32 0x926596a465b364b3b48395739653b45365b263b2635232b15271b231b32153219650945043502130321095b843b8b475b17565b3b28321739073504365b26352b1527032857154714371827152713271b23170316320)) = box27923_7_gram9_run0 := by decide +kernel

private def box27923_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram9_run0.bind (run row27923Orientation.signs 11 0x926596a465b364b3b48395739653b45365b263b26352))).map Grid.toRows)
private def box27923_7_gram9_run32 : Option (Grid 12) := box27923_7_gram9_run32Rows.map Grid.ofRows
private theorem box27923_7_gram9_run32_eq : (box27923_7_gram9_run0.bind (run row27923Orientation.signs 11 0x926596a465b364b3b48395739653b45365b263b26352)) = box27923_7_gram9_run32 := by decide +kernel

private theorem box27923_7_gram9_run : box27923_7_gram8_left.bind (run row27923Orientation.signs 43 0x926596a465b364b3b48395739653b45365b263b2635232b15271b231b32153219650945043502130321095b843b8b475b17565b3b28321739073504365b26352b1527032857154714371827152713271b23170316320) = box27923_7_gram9_run32 :=
  run_from_eq row27923Orientation.signs 32 11 0x926596a465b364b3b48395739653b45365b263b2635232b15271b231b32153219650945043502130321095b843b8b475b17565b3b28321739073504365b26352b1527032857154714371827152713271b23170316320 box27923_7_gram9_run0_eq (box27923_7_gram9_run32_eq)

def box27923_7_gram9 : Tree 12 := .close 43 0x926596a465b364b3b48395739653b45365b263b2635232b15271b231b32153219650945043502130321095b843b8b475b17565b3b28321739073504365b26352b1527032857154714371827152713271b23170316320
private theorem box27923_7_gram9_checked : box27923_7_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram9_run (by decide +kernel)

private def box27923_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram8_right.bind (run row27923Orientation.signs 32 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8b39885b7b475b17565b38193b783b97395739073b75370535341632095b843b891b8b398b4758193b9739173b75365b263526052857154715371437152714350))).map Grid.toRows)
private def box27923_7_gram10_run0 : Option (Grid 12) := box27923_7_gram10_run0Rows.map Grid.ofRows
private theorem box27923_7_gram10_run0_eq : (box27923_7_gram8_right.bind (run row27923Orientation.signs 32 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8b39885b7b475b17565b38193b783b97395739073b75370535341632095b843b891b8b398b4758193b9739173b75365b263526052857154715371437152714350)) = box27923_7_gram10_run0 := by decide +kernel

private def box27923_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram10_run0.bind (run row27923Orientation.signs 32 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8))).map Grid.toRows)
private def box27923_7_gram10_run32 : Option (Grid 12) := box27923_7_gram10_run32Rows.map Grid.ofRows
private theorem box27923_7_gram10_run32_eq : (box27923_7_gram10_run0.bind (run row27923Orientation.signs 32 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8)) = box27923_7_gram10_run32 := by decide +kernel

private def box27923_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram10_run32.bind (run row27923Orientation.signs 29 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753))).map Grid.toRows)
private def box27923_7_gram10_run64 : Option (Grid 12) := box27923_7_gram10_run64Rows.map Grid.ofRows
private theorem box27923_7_gram10_run64_eq : (box27923_7_gram10_run32.bind (run row27923Orientation.signs 29 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753)) = box27923_7_gram10_run64 := by decide +kernel

private theorem box27923_7_gram10_run : box27923_7_gram8_right.bind (run row27923Orientation.signs 93 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8b39885b7b475b17565b38193b783b97395739073b75370535341632095b843b891b8b398b4758193b9739173b75365b263526052857154715371437152714350) = box27923_7_gram10_run64 :=
  run_from_eq row27923Orientation.signs 32 61 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8b39885b7b475b17565b38193b783b97395739073b75370535341632095b843b891b8b398b4758193b9739173b75365b263526052857154715371437152714350 box27923_7_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 29 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8 box27923_7_gram10_run32_eq (box27923_7_gram10_run64_eq))

def box27923_7_gram10 : Tree 12 := .close 93 0xa194a154a592a192a562a29194715271a5412130321095b891b83297a2b692b694a6b17596a4a18465b364b38193b783b283b97392739173b753ba43965263528571947152715341b2319650213095b843b891b892b6b475b175b38465b38193b783978363528571847132715341b231965095b873b843b891b8b39885b7b475b17565b38193b783b97395739073b75370535341632095b843b891b8b398b4758193b9739173b75365b263526052857154715371437152714350
private theorem box27923_7_gram10_checked : box27923_7_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27923_7_gram10_run (by decide +kernel)

def box27923_7_gram8 : Tree 12 := .split 29 0x605250b1b031b175b783b152b231b398b973b152b231b398b175b783b283b9739172b398b9739273b39885b7b7839783b973b073b753b0517031 1 7 (-102345187875804) box27923_7_gram9 box27923_7_gram10
private theorem box27923_7_gram8_checked : box27923_7_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_7_gram8_run box27923_7_gram8_left_eq box27923_7_gram8_right_eq box27923_7_gram9_checked box27923_7_gram10_checked

private def box27923_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram7_right.bind (run row27923Orientation.signs 30 0x65b365929562965263529532527153212130321095b865b39283b9738573827365327132527185217321532121306320321021736352605250323271))).map Grid.toRows)
private def box27923_7_gram11_run0 : Option (Grid 12) := box27923_7_gram11_run0Rows.map Grid.ofRows
private theorem box27923_7_gram11_run0_eq : (box27923_7_gram7_right.bind (run row27923Orientation.signs 30 0x65b365929562965263529532527153212130321095b865b39283b9738573827365327132527185217321532121306320321021736352605250323271)) = box27923_7_gram11_run0 := by decide +kernel

private theorem box27923_7_gram11_run : box27923_7_gram7_right.bind (run row27923Orientation.signs 30 0x65b365929562965263529532527153212130321095b865b39283b9738573827365327132527185217321532121306320321021736352605250323271) = box27923_7_gram11_run0 :=
  box27923_7_gram11_run0_eq

def box27923_7_gram11 : Tree 12 := .close 30 0x65b365929562965263529532527153212130321095b865b39283b9738573827365327132527185217321532121306320321021736352605250323271
private theorem box27923_7_gram11_checked : box27923_7_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_7_gram11_run (by decide +kernel)

def box27923_7_gram7 : Tree 12 := .split 16 0x5321502132105043213032109283213032102130321021305471437182713271 3 7 (93488898500248) box27923_7_gram8 box27923_7_gram11
private theorem box27923_7_gram7_checked : box27923_7_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27923_7_gram7_run box27923_7_gram7_left_eq box27923_7_gram7_right_eq box27923_7_gram8_checked box27923_7_gram11_checked

private def box27923_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram6_right.bind (run row27923Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27923_7_gram12_run0 : Option (Grid 12) := box27923_7_gram12_run0Rows.map Grid.ofRows
private theorem box27923_7_gram12_run0_eq : (box27923_7_gram6_right.bind (run row27923Orientation.signs 1 0x5471)) = box27923_7_gram12_run0 := by decide +kernel

private theorem box27923_7_gram12_run : box27923_7_gram6_right.bind (run row27923Orientation.signs 1 0x5471) = box27923_7_gram12_run0 :=
  box27923_7_gram12_run0_eq

private def box27923_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram12_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27923_7_gram12_left : Option (Grid 12) := box27923_7_gram12_leftRows.map Grid.ofRows
private theorem box27923_7_gram12_left_eq : splitChild? row27923Orientation.signs box27923_7_gram12_run0 0 0 3 7 (93488898500248) false = box27923_7_gram12_left := by decide +kernel

private def box27923_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram12_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27923_7_gram12_right : Option (Grid 12) := box27923_7_gram12_rightRows.map Grid.ofRows
private theorem box27923_7_gram12_right_eq : splitChild? row27923Orientation.signs box27923_7_gram12_run0 0 0 3 7 (93488898500248) true = box27923_7_gram12_right := by decide +kernel

private def box27923_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram12_left.bind (run row27923Orientation.signs 12 0xb398b973b398b973b398b78397839283b9738273b7535371))).map Grid.toRows)
private def box27923_7_gram13_run0 : Option (Grid 12) := box27923_7_gram13_run0Rows.map Grid.ofRows
private theorem box27923_7_gram13_run0_eq : (box27923_7_gram12_left.bind (run row27923Orientation.signs 12 0xb398b973b398b973b398b78397839283b9738273b7535371)) = box27923_7_gram13_run0 := by decide +kernel

private theorem box27923_7_gram13_run : box27923_7_gram12_left.bind (run row27923Orientation.signs 12 0xb398b973b398b973b398b78397839283b9738273b7535371) = box27923_7_gram13_run0 :=
  box27923_7_gram13_run0_eq

private def box27923_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram13_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27923_7_gram13_left : Option (Grid 12) := box27923_7_gram13_leftRows.map Grid.ofRows
private theorem box27923_7_gram13_left_eq : splitChild? row27923Orientation.signs box27923_7_gram13_run0 0 0 1 7 (-79145591760654) false = box27923_7_gram13_left := by decide +kernel

private def box27923_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram13_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27923_7_gram13_right : Option (Grid 12) := box27923_7_gram13_rightRows.map Grid.ofRows
private theorem box27923_7_gram13_right_eq : splitChild? row27923Orientation.signs box27923_7_gram13_run0 0 0 1 7 (-79145591760654) true = box27923_7_gram13_right := by decide +kernel

private def box27923_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram13_left.bind (run row27923Orientation.signs 32 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193b783b973b7539471847153412130321094b891b8b398b475b1758193b783b9818471437191b8b3984375b175b783b973917381732173b7535471537182713271))).map Grid.toRows)
private def box27923_7_gram14_run0 : Option (Grid 12) := box27923_7_gram14_run0Rows.map Grid.ofRows
private theorem box27923_7_gram14_run0_eq : (box27923_7_gram13_left.bind (run row27923Orientation.signs 32 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193b783b973b7539471847153412130321094b891b8b398b475b1758193b783b9818471437191b8b3984375b175b783b973917381732173b7535471537182713271)) = box27923_7_gram14_run0 := by decide +kernel

private def box27923_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram14_run0.bind (run row27923Orientation.signs 32 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193))).map Grid.toRows)
private def box27923_7_gram14_run32 : Option (Grid 12) := box27923_7_gram14_run32Rows.map Grid.ofRows
private theorem box27923_7_gram14_run32_eq : (box27923_7_gram14_run0.bind (run row27923Orientation.signs 32 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193)) = box27923_7_gram14_run32 := by decide +kernel

private def box27923_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram14_run32.bind (run row27923Orientation.signs 23 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b8))).map Grid.toRows)
private def box27923_7_gram14_run64 : Option (Grid 12) := box27923_7_gram14_run64Rows.map Grid.ofRows
private theorem box27923_7_gram14_run64_eq : (box27923_7_gram14_run32.bind (run row27923Orientation.signs 23 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b8)) = box27923_7_gram14_run64 := by decide +kernel

private theorem box27923_7_gram14_run : box27923_7_gram13_left.bind (run row27923Orientation.signs 87 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193b783b973b7539471847153412130321094b891b8b398b475b1758193b783b9818471437191b8b3984375b175b783b973917381732173b7535471537182713271) = box27923_7_gram14_run64 :=
  run_from_eq row27923Orientation.signs 32 55 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193b783b973b7539471847153412130321094b891b8b398b475b1758193b783b9818471437191b8b3984375b175b783b973917381732173b7535471537182713271 box27923_7_gram14_run0_eq (run_from_eq row27923Orientation.signs 32 23 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193 box27923_7_gram14_run32_eq (box27923_7_gram14_run64_eq))

def box27923_7_gram14 : Tree 12 := .close 87 0x52a995b85287a2b6a295ba84a574a2749573b2739273b753ba43a891a791a39185718471927132715341321095b873b891b8b39885b7a897b475b175a784a184a1748193b78397839173b7534253a791b9818471437153412130321073b843b891b8b398b475b175a194a1848193b783b973b7539471847153412130321094b891b8b398b475b1758193b783b9818471437191b8b3984375b175b783b973917381732173b7535471537182713271
private theorem box27923_7_gram14_checked : box27923_7_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram14_run (by decide +kernel)

private def box27923_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram13_right.bind (run row27923Orientation.signs 32 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b894b873b891b7b475b175a194a784a184b78397839173b7538571947184715371437194b873b8b39885b791b7b4754375b175b783b97391738173b75354715371))).map Grid.toRows)
private def box27923_7_gram15_run0 : Option (Grid 12) := box27923_7_gram15_run0Rows.map Grid.ofRows
private theorem box27923_7_gram15_run0_eq : (box27923_7_gram13_right.bind (run row27923Orientation.signs 32 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b894b873b891b7b475b175a194a784a184b78397839173b7538571947184715371437194b873b8b39885b791b7b4754375b175b783b97391738173b75354715371)) = box27923_7_gram15_run0 := by decide +kernel

private def box27923_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram15_run0.bind (run row27923Orientation.signs 30 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b8))).map Grid.toRows)
private def box27923_7_gram15_run32 : Option (Grid 12) := box27923_7_gram15_run32Rows.map Grid.ofRows
private theorem box27923_7_gram15_run32_eq : (box27923_7_gram15_run0.bind (run row27923Orientation.signs 30 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b8)) = box27923_7_gram15_run32 := by decide +kernel

private theorem box27923_7_gram15_run : box27923_7_gram13_right.bind (run row27923Orientation.signs 62 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b894b873b891b7b475b175a194a784a184b78397839173b7538571947184715371437194b873b8b39885b791b7b4754375b175b783b97391738173b75354715371) = box27923_7_gram15_run32 :=
  run_from_eq row27923Orientation.signs 32 30 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b894b873b891b7b475b175a194a784a184b78397839173b7538571947184715371437194b873b8b39885b791b7b4754375b175b783b97391738173b75354715371 box27923_7_gram15_run0_eq (box27923_7_gram15_run32_eq)

def box27923_7_gram15 : Tree 12 := .close 62 0x52a995b885b7a2b6a574b783b2739273a253ba43a352a79132715341327073b891b7a395b475a394a574a174b753a7919571947143715341703195b894b873b891b7b475b175a194a784a184b78397839173b7538571947184715371437194b873b8b39885b791b7b4754375b175b783b97391738173b75354715371
private theorem box27923_7_gram15_checked : box27923_7_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27923_7_gram15_run (by decide +kernel)

def box27923_7_gram13 : Tree 12 := .split 12 0xb398b973b398b973b398b78397839283b9738273b7535371 1 7 (-79145591760654) box27923_7_gram14 box27923_7_gram15
private theorem box27923_7_gram13_checked : box27923_7_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27923_7_gram13_run box27923_7_gram13_left_eq box27923_7_gram13_right_eq box27923_7_gram14_checked box27923_7_gram15_checked

private def box27923_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram12_right.bind (run row27923Orientation.signs 16 0x9572321092732130321092714251502121303210917321309783928382733271))).map Grid.toRows)
private def box27923_7_gram16_run0 : Option (Grid 12) := box27923_7_gram16_run0Rows.map Grid.ofRows
private theorem box27923_7_gram16_run0_eq : (box27923_7_gram12_right.bind (run row27923Orientation.signs 16 0x9572321092732130321092714251502121303210917321309783928382733271)) = box27923_7_gram16_run0 := by decide +kernel

private theorem box27923_7_gram16_run : box27923_7_gram12_right.bind (run row27923Orientation.signs 16 0x9572321092732130321092714251502121303210917321309783928382733271) = box27923_7_gram16_run0 :=
  box27923_7_gram16_run0_eq

private def box27923_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram16_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27923_7_gram16_left : Option (Grid 12) := box27923_7_gram16_leftRows.map Grid.ofRows
private theorem box27923_7_gram16_left_eq : splitChild? row27923Orientation.signs box27923_7_gram16_run0 0 0 1 7 (-79145591760654) false = box27923_7_gram16_left := by decide +kernel

private def box27923_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram16_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27923_7_gram16_right : Option (Grid 12) := box27923_7_gram16_rightRows.map Grid.ofRows
private theorem box27923_7_gram16_right_eq : splitChild? row27923Orientation.signs box27923_7_gram16_run0 0 0 1 7 (-79145591760654) true = box27923_7_gram16_right := by decide +kernel

private def box27923_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram16_left.bind (run row27923Orientation.signs 32 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b2635281328032847152714051532150214350213063203210b2838273b2536052813252715321502121303210504343502130827380735043703254714371827132717031))).map Grid.toRows)
private def box27923_7_gram17_run0 : Option (Grid 12) := box27923_7_gram17_run0Rows.map Grid.ofRows
private theorem box27923_7_gram17_run0_eq : (box27923_7_gram16_left.bind (run row27923Orientation.signs 32 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b2635281328032847152714051532150214350213063203210b2838273b2536052813252715321502121303210504343502130827380735043703254714371827132717031)) = box27923_7_gram17_run0 := by decide +kernel

private def box27923_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram17_run0.bind (run row27923Orientation.signs 32 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b263528132))).map Grid.toRows)
private def box27923_7_gram17_run32 : Option (Grid 12) := box27923_7_gram17_run32Rows.map Grid.ofRows
private theorem box27923_7_gram17_run32_eq : (box27923_7_gram17_run0.bind (run row27923Orientation.signs 32 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b263528132)) = box27923_7_gram17_run32 := by decide +kernel

private def box27923_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram17_run32.bind (run row27923Orientation.signs 25 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b7818471))).map Grid.toRows)
private def box27923_7_gram17_run64 : Option (Grid 12) := box27923_7_gram17_run64Rows.map Grid.ofRows
private theorem box27923_7_gram17_run64_eq : (box27923_7_gram17_run32.bind (run row27923Orientation.signs 25 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b7818471)) = box27923_7_gram17_run64 := by decide +kernel

private theorem box27923_7_gram17_run : box27923_7_gram16_left.bind (run row27923Orientation.signs 89 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b2635281328032847152714051532150214350213063203210b2838273b2536052813252715321502121303210504343502130827380735043703254714371827132717031) = box27923_7_gram17_run64 :=
  run_from_eq row27923Orientation.signs 32 57 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b2635281328032847152714051532150214350213063203210b2838273b2536052813252715321502121303210504343502130827380735043703254714371827132717031 box27923_7_gram17_run0_eq (run_from_eq row27923Orientation.signs 32 25 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b263528132 box27923_7_gram17_run32_eq (box27923_7_gram17_run64_eq))

def box27923_7_gram17 : Tree 12 := .close 89 0x96a464b39653956263525271532194802130321064a994a66395b47565b364b3928395738273b753b45396526352b78184715321948043502130321064a9b47565b3928396536352b1528132803284715271405153215021948096502130321065b3957382739073b253504365b2635281328032847152714051532150214350213063203210b2838273b2536052813252715321502121303210504343502130827380735043703254714371827132717031
private theorem box27923_7_gram17_checked : box27923_7_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram17_run (by decide +kernel)

private def box27923_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram16_right.bind (run row27923Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27923_7_gram18_run0 : Option (Grid 12) := box27923_7_gram18_run0Rows.map Grid.ofRows
private theorem box27923_7_gram18_run0_eq : (box27923_7_gram16_right.bind (run row27923Orientation.signs 2 0x43505471)) = box27923_7_gram18_run0 := by decide +kernel

private theorem box27923_7_gram18_run : box27923_7_gram16_right.bind (run row27923Orientation.signs 2 0x43505471) = box27923_7_gram18_run0 :=
  box27923_7_gram18_run0_eq

private def box27923_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram18_run0 0 0 3 7 (104814345689621) false).map Grid.toRows)
private def box27923_7_gram18_left : Option (Grid 12) := box27923_7_gram18_leftRows.map Grid.ofRows
private theorem box27923_7_gram18_left_eq : splitChild? row27923Orientation.signs box27923_7_gram18_run0 0 0 3 7 (104814345689621) false = box27923_7_gram18_left := by decide +kernel

private def box27923_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram18_run0 0 0 3 7 (104814345689621) true).map Grid.toRows)
private def box27923_7_gram18_right : Option (Grid 12) := box27923_7_gram18_rightRows.map Grid.ofRows
private theorem box27923_7_gram18_right_eq : splitChild? row27923Orientation.signs box27923_7_gram18_run0 0 0 3 7 (104814345689621) true = box27923_7_gram18_right := by decide +kernel

private def box27923_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram18_left.bind (run row27923Orientation.signs 32 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791a39195719471847192713210b398a897b475a194a784a1848193b783b973957391739471847142712180b3989783b9738273917381738073b753537143717031))).map Grid.toRows)
private def box27923_7_gram19_run0 : Option (Grid 12) := box27923_7_gram19_run0Rows.map Grid.ofRows
private theorem box27923_7_gram19_run0_eq : (box27923_7_gram18_left.bind (run row27923Orientation.signs 32 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791a39195719471847192713210b398a897b475a194a784a1848193b783b973957391739471847142712180b3989783b9738273917381738073b753537143717031)) = box27923_7_gram19_run0 := by decide +kernel

private def box27923_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram19_run0.bind (run row27923Orientation.signs 26 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791))).map Grid.toRows)
private def box27923_7_gram19_run32 : Option (Grid 12) := box27923_7_gram19_run32Rows.map Grid.ofRows
private theorem box27923_7_gram19_run32_eq : (box27923_7_gram19_run0.bind (run row27923Orientation.signs 26 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791)) = box27923_7_gram19_run32 := by decide +kernel

private theorem box27923_7_gram19_run : box27923_7_gram18_left.bind (run row27923Orientation.signs 58 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791a39195719471847192713210b398a897b475a194a784a1848193b783b973957391739471847142712180b3989783b9738273917381738073b753537143717031) = box27923_7_gram19_run32 :=
  run_from_eq row27923Orientation.signs 32 26 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791a39195719471847192713210b398a897b475a194a784a1848193b783b973957391739471847142712180b3989783b9738273917381738073b753537143717031 box27923_7_gram19_run0_eq (box27923_7_gram19_run32_eq)

def box27923_7_gram19 : Tree 12 := .close 58 0xa174a793a192a372a742a791a28182714271a821213042a93297a2b692a5a395a295a184a574a274a174b2739273ba43a891a791a39195719471847192713210b398a897b475a194a784a1848193b783b973957391739471847142712180b3989783b9738273917381738073b753537143717031
private theorem box27923_7_gram19_checked : box27923_7_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram19_run (by decide +kernel)

private def box27923_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram18_right.bind (run row27923Orientation.signs 32 0xa2b6a295a574a7939273ba53b253a543a35252713210a395a574a7912130a174a791a174a791a194a784a1849471847181939573917353714371532197833271))).map Grid.toRows)
private def box27923_7_gram20_run0 : Option (Grid 12) := box27923_7_gram20_run0Rows.map Grid.ofRows
private theorem box27923_7_gram20_run0_eq : (box27923_7_gram18_right.bind (run row27923Orientation.signs 32 0xa2b6a295a574a7939273ba53b253a543a35252713210a395a574a7912130a174a791a174a791a194a784a1849471847181939573917353714371532197833271)) = box27923_7_gram20_run0 := by decide +kernel

private theorem box27923_7_gram20_run : box27923_7_gram18_right.bind (run row27923Orientation.signs 32 0xa2b6a295a574a7939273ba53b253a543a35252713210a395a574a7912130a174a791a174a791a194a784a1849471847181939573917353714371532197833271) = box27923_7_gram20_run0 :=
  box27923_7_gram20_run0_eq

def box27923_7_gram20 : Tree 12 := .close 32 0xa2b6a295a574a7939273ba53b253a543a35252713210a395a574a7912130a174a791a174a791a194a784a1849471847181939573917353714371532197833271
private theorem box27923_7_gram20_checked : box27923_7_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27923_7_gram20_run (by decide +kernel)

def box27923_7_gram18 : Tree 12 := .split 2 0x43505471 3 7 (104814345689621) box27923_7_gram19 box27923_7_gram20
private theorem box27923_7_gram18_checked : box27923_7_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram18_run box27923_7_gram18_left_eq box27923_7_gram18_right_eq box27923_7_gram19_checked box27923_7_gram20_checked

def box27923_7_gram16 : Tree 12 := .split 16 0x9572321092732130321092714251502121303210917321309783928382733271 1 7 (-79145591760654) box27923_7_gram17 box27923_7_gram18
private theorem box27923_7_gram16_checked : box27923_7_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram16_run box27923_7_gram16_left_eq box27923_7_gram16_right_eq box27923_7_gram17_checked box27923_7_gram18_checked

def box27923_7_gram12 : Tree 12 := .split 1 0x5471 3 7 (93488898500248) box27923_7_gram13 box27923_7_gram16
private theorem box27923_7_gram12_checked : box27923_7_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram12_run box27923_7_gram12_left_eq box27923_7_gram12_right_eq box27923_7_gram13_checked box27923_7_gram16_checked

def box27923_7_gram6 : Tree 12 := .split 0 0x0 1 7 (-90745389818229) box27923_7_gram7 box27923_7_gram12
private theorem box27923_7_gram6_checked : box27923_7_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram6_run box27923_7_gram6_left_eq box27923_7_gram6_right_eq box27923_7_gram7_checked box27923_7_gram12_checked

def box27923_7_gram4 : Tree 12 := .split 1 0x8271 3 7 (70838004121503) box27923_7_gram5 box27923_7_gram6
private theorem box27923_7_gram4_checked : box27923_7_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_7_gram4_run box27923_7_gram4_left_eq box27923_7_gram4_right_eq box27923_7_gram5_checked box27923_7_gram6_checked

private def box27923_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram3_right.bind (run row27923Orientation.signs 15 0x715454717154547171545471715454717154547171545471854171545471))).map Grid.toRows)
private def box27923_7_gram21_run0 : Option (Grid 12) := box27923_7_gram21_run0Rows.map Grid.ofRows
private theorem box27923_7_gram21_run0_eq : (box27923_7_gram3_right.bind (run row27923Orientation.signs 15 0x715454717154547171545471715454717154547171545471854171545471)) = box27923_7_gram21_run0 := by decide +kernel

private theorem box27923_7_gram21_run : box27923_7_gram3_right.bind (run row27923Orientation.signs 15 0x715454717154547171545471715454717154547171545471854171545471) = box27923_7_gram21_run0 :=
  box27923_7_gram21_run0_eq

private def box27923_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram21_run0 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27923_7_gram21_left : Option (Grid 12) := box27923_7_gram21_leftRows.map Grid.ofRows
private theorem box27923_7_gram21_left_eq : splitChild? row27923Orientation.signs box27923_7_gram21_run0 0 0 3 7 (70838004121503) false = box27923_7_gram21_left := by decide +kernel

private def box27923_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram21_run0 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27923_7_gram21_right : Option (Grid 12) := box27923_7_gram21_rightRows.map Grid.ofRows
private theorem box27923_7_gram21_right_eq : splitChild? row27923Orientation.signs box27923_7_gram21_run0 0 0 3 7 (70838004121503) true = box27923_7_gram21_right := by decide +kernel

private def box27923_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_7_gram22_run0 : Option (Grid 12) := box27923_7_gram22_run0Rows.map Grid.ofRows
private theorem box27923_7_gram22_run0_eq : (box27923_7_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_7_gram22_run0 := by decide +kernel

private theorem box27923_7_gram22_run : box27923_7_gram21_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_7_gram22_run0 :=
  box27923_7_gram22_run0_eq

def box27923_7_gram22 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_7_gram22_checked : box27923_7_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram22_run (by decide +kernel)

private def box27923_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram21_right.bind (run row27923Orientation.signs 12 0x95b894b8b475437597839283b9738273b753857184715371))).map Grid.toRows)
private def box27923_7_gram23_run0 : Option (Grid 12) := box27923_7_gram23_run0Rows.map Grid.ofRows
private theorem box27923_7_gram23_run0_eq : (box27923_7_gram21_right.bind (run row27923Orientation.signs 12 0x95b894b8b475437597839283b9738273b753857184715371)) = box27923_7_gram23_run0 := by decide +kernel

private theorem box27923_7_gram23_run : box27923_7_gram21_right.bind (run row27923Orientation.signs 12 0x95b894b8b475437597839283b9738273b753857184715371) = box27923_7_gram23_run0 :=
  box27923_7_gram23_run0_eq

private def box27923_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram23_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27923_7_gram23_left : Option (Grid 12) := box27923_7_gram23_leftRows.map Grid.ofRows
private theorem box27923_7_gram23_left_eq : splitChild? row27923Orientation.signs box27923_7_gram23_run0 0 0 3 7 (93488898500248) false = box27923_7_gram23_left := by decide +kernel

private def box27923_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_7_gram23_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27923_7_gram23_right : Option (Grid 12) := box27923_7_gram23_rightRows.map Grid.ofRows
private theorem box27923_7_gram23_right_eq : splitChild? row27923Orientation.signs box27923_7_gram23_run0 0 0 3 7 (93488898500248) true = box27923_7_gram23_right := by decide +kernel

private def box27923_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram23_left.bind (run row27923Orientation.signs 32 0xa2b6a295a574a274b27392735273b75392534253ba43a7919571537143713271327095b873b885b7b387b475a194b783978394839173b7539453537143717031))).map Grid.toRows)
private def box27923_7_gram24_run0 : Option (Grid 12) := box27923_7_gram24_run0Rows.map Grid.ofRows
private theorem box27923_7_gram24_run0_eq : (box27923_7_gram23_left.bind (run row27923Orientation.signs 32 0xa2b6a295a574a274b27392735273b75392534253ba43a7919571537143713271327095b873b885b7b387b475a194b783978394839173b7539453537143717031)) = box27923_7_gram24_run0 := by decide +kernel

private theorem box27923_7_gram24_run : box27923_7_gram23_left.bind (run row27923Orientation.signs 32 0xa2b6a295a574a274b27392735273b75392534253ba43a7919571537143713271327095b873b885b7b387b475a194b783978394839173b7539453537143717031) = box27923_7_gram24_run0 :=
  box27923_7_gram24_run0_eq

def box27923_7_gram24 : Tree 12 := .close 32 0xa2b6a295a574a274b27392735273b75392534253ba43a7919571537143713271327095b873b885b7b387b475a194b783978394839173b7539453537143717031
private theorem box27923_7_gram24_checked : box27923_7_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box27923_7_gram24_run (by decide +kernel)

private def box27923_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram23_right.bind (run row27923Orientation.signs 32 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a79195719271527142712130321095b8b475a394a194a784a1849173b753b78185719471847153412130321094b8b475b1759783b973917381732173b753b4534253537143713271))).map Grid.toRows)
private def box27923_7_gram25_run0 : Option (Grid 12) := box27923_7_gram25_run0Rows.map Grid.ofRows
private theorem box27923_7_gram25_run0_eq : (box27923_7_gram23_right.bind (run row27923Orientation.signs 32 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a79195719271527142712130321095b8b475a394a194a784a1849173b753b78185719471847153412130321094b8b475b1759783b973917381732173b753b4534253537143713271)) = box27923_7_gram25_run0 := by decide +kernel

private def box27923_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_7_gram25_run0.bind (run row27923Orientation.signs 23 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a791957192715271))).map Grid.toRows)
private def box27923_7_gram25_run32 : Option (Grid 12) := box27923_7_gram25_run32Rows.map Grid.ofRows
private theorem box27923_7_gram25_run32_eq : (box27923_7_gram25_run0.bind (run row27923Orientation.signs 23 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a791957192715271)) = box27923_7_gram25_run32 := by decide +kernel

private theorem box27923_7_gram25_run : box27923_7_gram23_right.bind (run row27923Orientation.signs 55 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a79195719271527142712130321095b8b475a394a194a784a1849173b753b78185719471847153412130321094b8b475b1759783b973917381732173b753b4534253537143713271) = box27923_7_gram25_run32 :=
  run_from_eq row27923Orientation.signs 32 23 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a79195719271527142712130321095b8b475a394a194a784a1849173b753b78185719471847153412130321094b8b475b1759783b973917381732173b753b4534253537143713271 box27923_7_gram25_run0_eq (box27923_7_gram25_run32_eq)

def box27923_7_gram25 : Tree 12 := .close 55 0xb2a6ba53b253a253a543ba62a352527121303210a2b6b2a6a395a295a574a2749273b253ba43a79195719271527142712130321095b8b475a394a194a784a1849173b753b78185719471847153412130321094b8b475b1759783b973917381732173b753b4534253537143713271
private theorem box27923_7_gram25_checked : box27923_7_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27923_7_gram25_run (by decide +kernel)

def box27923_7_gram23 : Tree 12 := .split 12 0x95b894b8b475437597839283b9738273b753857184715371 3 7 (93488898500248) box27923_7_gram24 box27923_7_gram25
private theorem box27923_7_gram23_checked : box27923_7_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram23_run box27923_7_gram23_left_eq box27923_7_gram23_right_eq box27923_7_gram24_checked box27923_7_gram25_checked

def box27923_7_gram21 : Tree 12 := .split 15 0x715454717154547171545471715454717154547171545471854171545471 3 7 (70838004121503) box27923_7_gram22 box27923_7_gram23
private theorem box27923_7_gram21_checked : box27923_7_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_7_gram21_run box27923_7_gram21_left_eq box27923_7_gram21_right_eq box27923_7_gram22_checked box27923_7_gram23_checked

def box27923_7_gram3 : Tree 12 := .split 0 0x0 1 7 (-67545793703079) box27923_7_gram4 box27923_7_gram21
theorem box27923_7_gram3_checked : box27923_7_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27923_7_gram3_run box27923_7_gram3_left_eq box27923_7_gram3_right_eq box27923_7_gram4_checked box27923_7_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
