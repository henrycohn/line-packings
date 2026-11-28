module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram828_run : box27686_16_gram827_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram827_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram827_left

private def box27686_16_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram827_left 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram828_left : Option (Grid 12) := box27686_16_gram828_leftRows.map Grid.ofRows
private theorem box27686_16_gram828_left_eq : splitChild? row27686Orientation.signs box27686_16_gram827_left 0 0 3 7 (75615993679327) false = box27686_16_gram828_left := by decide +kernel

private def box27686_16_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram827_left 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram828_right : Option (Grid 12) := box27686_16_gram828_rightRows.map Grid.ofRows
private theorem box27686_16_gram828_right_eq : splitChild? row27686Orientation.signs box27686_16_gram827_left 0 0 3 7 (75615993679327) true = box27686_16_gram828_right := by decide +kernel

private def box27686_16_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram828_left.bind (run row27686Orientation.signs 17 0x8173637287a1983032108173807387a121303210817387a121303210217370313270))).map Grid.toRows)
private def box27686_16_gram829_run0 : Option (Grid 12) := box27686_16_gram829_run0Rows.map Grid.ofRows
private theorem box27686_16_gram829_run0_eq : (box27686_16_gram828_left.bind (run row27686Orientation.signs 17 0x8173637287a1983032108173807387a121303210817387a121303210217370313270)) = box27686_16_gram829_run0 := by decide +kernel

private theorem box27686_16_gram829_run : box27686_16_gram828_left.bind (run row27686Orientation.signs 17 0x8173637287a1983032108173807387a121303210817387a121303210217370313270) = box27686_16_gram829_run0 :=
  box27686_16_gram829_run0_eq

private def box27686_16_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram829_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram829_left : Option (Grid 12) := box27686_16_gram829_leftRows.map Grid.ofRows
private theorem box27686_16_gram829_left_eq : splitChild? row27686Orientation.signs box27686_16_gram829_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram829_left := by decide +kernel

private def box27686_16_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram829_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram829_right : Option (Grid 12) := box27686_16_gram829_rightRows.map Grid.ofRows
private theorem box27686_16_gram829_right_eq : splitChild? row27686Orientation.signs box27686_16_gram829_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram829_right := by decide +kernel

private def box27686_16_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram829_left.bind (run row27686Orientation.signs 32 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a1847190319840917481939783917384a19871973140319174849397838473a2735273217387a1987154715371437197319180327043a7917497838173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_16_gram830_run0 : Option (Grid 12) := box27686_16_gram830_run0Rows.map Grid.ofRows
private theorem box27686_16_gram830_run0_eq : (box27686_16_gram829_left.bind (run row27686Orientation.signs 32 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a1847190319840917481939783917384a19871973140319174849397838473a2735273217387a1987154715371437197319180327043a7917497838173807387a175a1a471a3717031)) = box27686_16_gram830_run0 := by decide +kernel

private def box27686_16_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram830_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a18471903198409174))).map Grid.toRows)
private def box27686_16_gram830_run32 : Option (Grid 12) := box27686_16_gram830_run32Rows.map Grid.ofRows
private theorem box27686_16_gram830_run32_eq : (box27686_16_gram830_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a18471903198409174)) = box27686_16_gram830_run32 := by decide +kernel

private def box27686_16_gram830_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram830_run32.bind (run row27686Orientation.signs 32 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031))).map Grid.toRows)
private def box27686_16_gram830_run64 : Option (Grid 12) := box27686_16_gram830_run64Rows.map Grid.ofRows
private theorem box27686_16_gram830_run64_eq : (box27686_16_gram830_run32.bind (run row27686Orientation.signs 32 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031)) = box27686_16_gram830_run64 := by decide +kernel

private def box27686_16_gram830_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram830_run64.bind (run row27686Orientation.signs 7 0xb265b253b562b532b281b398b198))).map Grid.toRows)
private def box27686_16_gram830_run96 : Option (Grid 12) := box27686_16_gram830_run96Rows.map Grid.ofRows
private theorem box27686_16_gram830_run96_eq : (box27686_16_gram830_run64.bind (run row27686Orientation.signs 7 0xb265b253b562b532b281b398b198)) = box27686_16_gram830_run96 := by decide +kernel

private theorem box27686_16_gram830_run : box27686_16_gram829_left.bind (run row27686Orientation.signs 103 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a1847190319840917481939783917384a19871973140319174849397838473a2735273217387a1987154715371437197319180327043a7917497838173807387a175a1a471a3717031) = box27686_16_gram830_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a1847190319840917481939783917384a19871973140319174849397838473a2735273217387a1987154715371437197319180327043a7917497838173807387a175a1a471a3717031 box27686_16_gram830_run0_eq (run_from_eq row27686Orientation.signs 32 39 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a18471903198409174 box27686_16_gram830_run32_eq (run_from_eq row27686Orientation.signs 32 7 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031 box27686_16_gram830_run64_eq (box27686_16_gram830_run96_eq)))

def box27686_16_gram830 : Tree 12 := .close 103 0xb265b253b562b532b281b398b19852b6b1848193b27382739173817387a1b2a1ba81b7818471874184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b193819397839173807387a1b78184719731903184909840b398b794b194b1849174819397839173807387a1847190319840917481939783917384a19871973140319174849397838473a2735273217387a1987154715371437197319180327043a7917497838173807387a175a1a471a3717031
private theorem box27686_16_gram830_checked : box27686_16_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram830_run (by decide +kernel)

private def box27686_16_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram829_right.bind (run row27686Orientation.signs 32 0x862161a5a653635232108273527321303210817387a12130321086a58173a653635287a121306320321052738173607287a1857153712130321081732173765387a175a1a3717031))).map Grid.toRows)
private def box27686_16_gram831_run0 : Option (Grid 12) := box27686_16_gram831_run0Rows.map Grid.ofRows
private theorem box27686_16_gram831_run0_eq : (box27686_16_gram829_right.bind (run row27686Orientation.signs 32 0x862161a5a653635232108273527321303210817387a12130321086a58173a653635287a121306320321052738173607287a1857153712130321081732173765387a175a1a3717031)) = box27686_16_gram831_run0 := by decide +kernel

private def box27686_16_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram831_run0.bind (run row27686Orientation.signs 4 0x862161a5a6536352))).map Grid.toRows)
private def box27686_16_gram831_run32 : Option (Grid 12) := box27686_16_gram831_run32Rows.map Grid.ofRows
private theorem box27686_16_gram831_run32_eq : (box27686_16_gram831_run0.bind (run row27686Orientation.signs 4 0x862161a5a6536352)) = box27686_16_gram831_run32 := by decide +kernel

private theorem box27686_16_gram831_run : box27686_16_gram829_right.bind (run row27686Orientation.signs 36 0x862161a5a653635232108273527321303210817387a12130321086a58173a653635287a121306320321052738173607287a1857153712130321081732173765387a175a1a3717031) = box27686_16_gram831_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862161a5a653635232108273527321303210817387a12130321086a58173a653635287a121306320321052738173607287a1857153712130321081732173765387a175a1a3717031 box27686_16_gram831_run0_eq (box27686_16_gram831_run32_eq)

private def box27686_16_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram831_run32 0 0 1 10 (79948863757263) false).map Grid.toRows)
private def box27686_16_gram831_left : Option (Grid 12) := box27686_16_gram831_leftRows.map Grid.ofRows
private theorem box27686_16_gram831_left_eq : splitChild? row27686Orientation.signs box27686_16_gram831_run32 0 0 1 10 (79948863757263) false = box27686_16_gram831_left := by decide +kernel

private def box27686_16_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram831_run32 0 0 1 10 (79948863757263) true).map Grid.toRows)
private def box27686_16_gram831_right : Option (Grid 12) := box27686_16_gram831_rightRows.map Grid.ofRows
private theorem box27686_16_gram831_right_eq : splitChild? row27686Orientation.signs box27686_16_gram831_run32 0 0 1 10 (79948863757263) true = box27686_16_gram831_right := by decide +kernel

private def box27686_16_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram831_left.bind (run row27686Orientation.signs 24 0x8053856286525286826586738573827352736352763287a1537163a8a685857352738173a653765387a185a175a1a371))).map Grid.toRows)
private def box27686_16_gram832_run0 : Option (Grid 12) := box27686_16_gram832_run0Rows.map Grid.ofRows
private theorem box27686_16_gram832_run0_eq : (box27686_16_gram831_left.bind (run row27686Orientation.signs 24 0x8053856286525286826586738573827352736352763287a1537163a8a685857352738173a653765387a185a175a1a371)) = box27686_16_gram832_run0 := by decide +kernel

private theorem box27686_16_gram832_run : box27686_16_gram831_left.bind (run row27686Orientation.signs 24 0x8053856286525286826586738573827352736352763287a1537163a8a685857352738173a653765387a185a175a1a371) = box27686_16_gram832_run0 :=
  box27686_16_gram832_run0_eq

def box27686_16_gram832 : Tree 12 := .close 24 0x8053856286525286826586738573827352736352763287a1537163a8a685857352738173a653765387a185a175a1a371
private theorem box27686_16_gram832_checked : box27686_16_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram832_run (by decide +kernel)

private def box27686_16_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram831_right.bind (run row27686Orientation.signs 24 0x805385628671857182616175763287a1862163a886a561a5a6858573827352738173a6537653635287a15371527375a1))).map Grid.toRows)
private def box27686_16_gram833_run0 : Option (Grid 12) := box27686_16_gram833_run0Rows.map Grid.ofRows
private theorem box27686_16_gram833_run0_eq : (box27686_16_gram831_right.bind (run row27686Orientation.signs 24 0x805385628671857182616175763287a1862163a886a561a5a6858573827352738173a6537653635287a15371527375a1)) = box27686_16_gram833_run0 := by decide +kernel

private theorem box27686_16_gram833_run : box27686_16_gram831_right.bind (run row27686Orientation.signs 24 0x805385628671857182616175763287a1862163a886a561a5a6858573827352738173a6537653635287a15371527375a1) = box27686_16_gram833_run0 :=
  box27686_16_gram833_run0_eq

def box27686_16_gram833 : Tree 12 := .close 24 0x805385628671857182616175763287a1862163a886a561a5a6858573827352738173a6537653635287a15371527375a1
private theorem box27686_16_gram833_checked : box27686_16_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram833_run (by decide +kernel)

def box27686_16_gram831 : Tree 12 := .split 36 0x862161a5a653635232108273527321303210817387a12130321086a58173a653635287a121306320321052738173607287a1857153712130321081732173765387a175a1a3717031 1 10 (79948863757263) box27686_16_gram832 box27686_16_gram833
private theorem box27686_16_gram831_checked : box27686_16_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram829_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram831_run box27686_16_gram831_left_eq box27686_16_gram831_right_eq box27686_16_gram832_checked box27686_16_gram833_checked

def box27686_16_gram829 : Tree 12 := .split 17 0x8173637287a1983032108173807387a121303210817387a121303210217370313270 1 7 (-33774600269927) box27686_16_gram830 box27686_16_gram831
private theorem box27686_16_gram829_checked : box27686_16_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram829_run box27686_16_gram829_left_eq box27686_16_gram829_right_eq box27686_16_gram830_checked box27686_16_gram831_checked

private def box27686_16_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram828_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_16_gram834_run0 : Option (Grid 12) := box27686_16_gram834_run0Rows.map Grid.ofRows
private theorem box27686_16_gram834_run0_eq : (box27686_16_gram828_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_16_gram834_run0 := by decide +kernel

private theorem box27686_16_gram834_run : box27686_16_gram828_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_16_gram834_run0 :=
  box27686_16_gram834_run0_eq

private def box27686_16_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram834_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram834_left : Option (Grid 12) := box27686_16_gram834_leftRows.map Grid.ofRows
private theorem box27686_16_gram834_left_eq : splitChild? row27686Orientation.signs box27686_16_gram834_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram834_left := by decide +kernel

private def box27686_16_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram834_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram834_right : Option (Grid 12) := box27686_16_gram834_rightRows.map Grid.ofRows
private theorem box27686_16_gram834_right_eq : splitChild? row27686Orientation.signs box27686_16_gram834_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram834_right := by decide +kernel

private def box27686_16_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram834_left.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b18491748193978391738173807387a184719840917481939783917381738073984387a184a14031917484938193a98397838473a2732173914343713270983043a78073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_16_gram835_run0 : Option (Grid 12) := box27686_16_gram835_run0Rows.map Grid.ofRows
private theorem box27686_16_gram835_run0_eq : (box27686_16_gram834_left.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b18491748193978391738173807387a184719840917481939783917381738073984387a184a14031917484938193a98397838473a2732173914343713270983043a78073a07287a1a471a3717031)) = box27686_16_gram835_run0 := by decide +kernel

private def box27686_16_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram835_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b184917481939783917381738073))).map Grid.toRows)
private def box27686_16_gram835_run32 : Option (Grid 12) := box27686_16_gram835_run32Rows.map Grid.ofRows
private theorem box27686_16_gram835_run32_eq : (box27686_16_gram835_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b184917481939783917381738073)) = box27686_16_gram835_run32 := by decide +kernel

private def box27686_16_gram835_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram835_run32.bind (run row27686Orientation.signs 27 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b781408184719731))).map Grid.toRows)
private def box27686_16_gram835_run64 : Option (Grid 12) := box27686_16_gram835_run64Rows.map Grid.ofRows
private theorem box27686_16_gram835_run64_eq : (box27686_16_gram835_run32.bind (run row27686Orientation.signs 27 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b781408184719731)) = box27686_16_gram835_run64 := by decide +kernel

private theorem box27686_16_gram835_run : box27686_16_gram834_left.bind (run row27686Orientation.signs 91 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b18491748193978391738173807387a184719840917481939783917381738073984387a184a14031917484938193a98397838473a2732173914343713270983043a78073a07287a1a471a3717031) = box27686_16_gram835_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b18491748193978391738173807387a184719840917481939783917381738073984387a184a14031917484938193a98397838473a2732173914343713270983043a78073a07287a1a471a3717031 box27686_16_gram835_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b184917481939783917381738073 box27686_16_gram835_run32_eq (box27686_16_gram835_run64_eq))

def box27686_16_gram835 : Tree 12 := .close 91 0x80b990b88073b07287a1b781b281708187419031803184909840b297b197917481939783918382738173807387a1b78140818471973187319031803192a08490b198b197b184a974917481939783b1839183817387a1b781a0818731903184909840b398b794b194b18491748193978391738173807387a184719840917481939783917381738073984387a184a14031917484938193a98397838473a2732173914343713270983043a78073a07287a1a471a3717031
private theorem box27686_16_gram835_checked : box27686_16_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram834_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram835_run (by decide +kernel)

private def box27686_16_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram834_right.bind (run row27686Orientation.signs 3 0x327076517031))).map Grid.toRows)
private def box27686_16_gram836_run0 : Option (Grid 12) := box27686_16_gram836_run0Rows.map Grid.ofRows
private theorem box27686_16_gram836_run0_eq : (box27686_16_gram834_right.bind (run row27686Orientation.signs 3 0x327076517031)) = box27686_16_gram836_run0 := by decide +kernel

private theorem box27686_16_gram836_run : box27686_16_gram834_right.bind (run row27686Orientation.signs 3 0x327076517031) = box27686_16_gram836_run0 :=
  box27686_16_gram836_run0_eq

private def box27686_16_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram836_run0 0 0 1 10 (79948863757263) false).map Grid.toRows)
private def box27686_16_gram836_left : Option (Grid 12) := box27686_16_gram836_leftRows.map Grid.ofRows
private theorem box27686_16_gram836_left_eq : splitChild? row27686Orientation.signs box27686_16_gram836_run0 0 0 1 10 (79948863757263) false = box27686_16_gram836_left := by decide +kernel

private def box27686_16_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram836_run0 0 0 1 10 (79948863757263) true).map Grid.toRows)
private def box27686_16_gram836_right : Option (Grid 12) := box27686_16_gram836_rightRows.map Grid.ofRows
private theorem box27686_16_gram836_right_eq : splitChild? row27686Orientation.signs box27686_16_gram836_run0 0 0 1 10 (79948863757263) true = box27686_16_gram836_right := by decide +kernel

private def box27686_16_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram836_left.bind (run row27686Orientation.signs 11 0x87a185735273817387a1537163208173607287a175a1))).map Grid.toRows)
private def box27686_16_gram837_run0 : Option (Grid 12) := box27686_16_gram837_run0Rows.map Grid.ofRows
private theorem box27686_16_gram837_run0_eq : (box27686_16_gram836_left.bind (run row27686Orientation.signs 11 0x87a185735273817387a1537163208173607287a175a1)) = box27686_16_gram837_run0 := by decide +kernel

private theorem box27686_16_gram837_run : box27686_16_gram836_left.bind (run row27686Orientation.signs 11 0x87a185735273817387a1537163208173607287a175a1) = box27686_16_gram837_run0 :=
  box27686_16_gram837_run0_eq

private def box27686_16_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram837_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram837_left : Option (Grid 12) := box27686_16_gram837_leftRows.map Grid.ofRows
private theorem box27686_16_gram837_left_eq : splitChild? row27686Orientation.signs box27686_16_gram837_run0 0 0 3 7 (81584725255150) false = box27686_16_gram837_left := by decide +kernel

private def box27686_16_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram837_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram837_right : Option (Grid 12) := box27686_16_gram837_rightRows.map Grid.ofRows
private theorem box27686_16_gram837_right_eq : splitChild? row27686Orientation.signs box27686_16_gram837_run0 0 0 3 7 (81584725255150) true = box27686_16_gram837_right := by decide +kernel

private def box27686_16_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram837_left.bind (run row27686Orientation.signs 23 0x85628652528682658673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371))).map Grid.toRows)
private def box27686_16_gram838_run0 : Option (Grid 12) := box27686_16_gram838_run0Rows.map Grid.ofRows
private theorem box27686_16_gram838_run0_eq : (box27686_16_gram837_left.bind (run row27686Orientation.signs 23 0x85628652528682658673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371)) = box27686_16_gram838_run0 := by decide +kernel

private theorem box27686_16_gram838_run : box27686_16_gram837_left.bind (run row27686Orientation.signs 23 0x85628652528682658673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371) = box27686_16_gram838_run0 :=
  box27686_16_gram838_run0_eq

def box27686_16_gram838 : Tree 12 := .close 23 0x85628652528682658673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371
private theorem box27686_16_gram838_checked : box27686_16_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram838_run (by decide +kernel)

private def box27686_16_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram837_right.bind (run row27686Orientation.signs 32 0x7062768160816187617581738073763287a163a8a685867385738173a653635287a185a163717621327061a5a6858573527381732173a6537653635285a1a371537170313270))).map Grid.toRows)
private def box27686_16_gram839_run0 : Option (Grid 12) := box27686_16_gram839_run0Rows.map Grid.ofRows
private theorem box27686_16_gram839_run0_eq : (box27686_16_gram837_right.bind (run row27686Orientation.signs 32 0x7062768160816187617581738073763287a163a8a685867385738173a653635287a185a163717621327061a5a6858573527381732173a6537653635285a1a371537170313270)) = box27686_16_gram839_run0 := by decide +kernel

private def box27686_16_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram839_run0.bind (run row27686Orientation.signs 3 0x706276816081))).map Grid.toRows)
private def box27686_16_gram839_run32 : Option (Grid 12) := box27686_16_gram839_run32Rows.map Grid.ofRows
private theorem box27686_16_gram839_run32_eq : (box27686_16_gram839_run0.bind (run row27686Orientation.signs 3 0x706276816081)) = box27686_16_gram839_run32 := by decide +kernel

private theorem box27686_16_gram839_run : box27686_16_gram837_right.bind (run row27686Orientation.signs 35 0x7062768160816187617581738073763287a163a8a685867385738173a653635287a185a163717621327061a5a6858573527381732173a6537653635285a1a371537170313270) = box27686_16_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x7062768160816187617581738073763287a163a8a685867385738173a653635287a185a163717621327061a5a6858573527381732173a6537653635285a1a371537170313270 box27686_16_gram839_run0_eq (box27686_16_gram839_run32_eq)

def box27686_16_gram839 : Tree 12 := .close 35 0x7062768160816187617581738073763287a163a8a685867385738173a653635287a185a163717621327061a5a6858573527381732173a6537653635285a1a371537170313270
private theorem box27686_16_gram839_checked : box27686_16_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram839_run (by decide +kernel)

def box27686_16_gram837 : Tree 12 := .split 11 0x87a185735273817387a1537163208173607287a175a1 3 7 (81584725255150) box27686_16_gram838 box27686_16_gram839
private theorem box27686_16_gram837_checked : box27686_16_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram837_run box27686_16_gram837_left_eq box27686_16_gram837_right_eq box27686_16_gram838_checked box27686_16_gram839_checked

private def box27686_16_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram836_right.bind (run row27686Orientation.signs 9 0x527387a15471537163208173607287a175a1))).map Grid.toRows)
private def box27686_16_gram840_run0 : Option (Grid 12) := box27686_16_gram840_run0Rows.map Grid.ofRows
private theorem box27686_16_gram840_run0_eq : (box27686_16_gram836_right.bind (run row27686Orientation.signs 9 0x527387a15471537163208173607287a175a1)) = box27686_16_gram840_run0 := by decide +kernel

private theorem box27686_16_gram840_run : box27686_16_gram836_right.bind (run row27686Orientation.signs 9 0x527387a15471537163208173607287a175a1) = box27686_16_gram840_run0 :=
  box27686_16_gram840_run0_eq

private def box27686_16_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram840_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram840_left : Option (Grid 12) := box27686_16_gram840_leftRows.map Grid.ofRows
private theorem box27686_16_gram840_left_eq : splitChild? row27686Orientation.signs box27686_16_gram840_run0 0 0 3 7 (81584725255150) false = box27686_16_gram840_left := by decide +kernel

private def box27686_16_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram840_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram840_right : Option (Grid 12) := box27686_16_gram840_rightRows.map Grid.ofRows
private theorem box27686_16_gram840_right_eq : splitChild? row27686Orientation.signs box27686_16_gram840_run0 0 0 3 7 (81584725255150) true = box27686_16_gram840_right := by decide +kernel

private def box27686_16_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram840_left.bind (run row27686Orientation.signs 24 0x528685738273527387a186717621321061758173217387a17621327061a581732173a65376536352a371537170313270))).map Grid.toRows)
private def box27686_16_gram841_run0 : Option (Grid 12) := box27686_16_gram841_run0Rows.map Grid.ofRows
private theorem box27686_16_gram841_run0_eq : (box27686_16_gram840_left.bind (run row27686Orientation.signs 24 0x528685738273527387a186717621321061758173217387a17621327061a581732173a65376536352a371537170313270)) = box27686_16_gram841_run0 := by decide +kernel

private theorem box27686_16_gram841_run : box27686_16_gram840_left.bind (run row27686Orientation.signs 24 0x528685738273527387a186717621321061758173217387a17621327061a581732173a65376536352a371537170313270) = box27686_16_gram841_run0 :=
  box27686_16_gram841_run0_eq

def box27686_16_gram841 : Tree 12 := .close 24 0x528685738273527387a186717621321061758173217387a17621327061a581732173a65376536352a371537170313270
private theorem box27686_16_gram841_checked : box27686_16_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram841_run (by decide +kernel)

private def box27686_16_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram840_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19671867195417621983096b8867561759783857381732173807387a1867176213270983061a5817321738073a653765391436352a371437170313270))).map Grid.toRows)
private def box27686_16_gram842_run0 : Option (Grid 12) := box27686_16_gram842_run0Rows.map Grid.ofRows
private theorem box27686_16_gram842_run0_eq : (box27686_16_gram840_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a19671867195417621983096b8867561759783857381732173807387a1867176213270983061a5817321738073a653765391436352a371437170313270)) = box27686_16_gram842_run0 := by decide +kernel

private def box27686_16_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram842_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_16_gram842_run32 : Option (Grid 12) := box27686_16_gram842_run32Rows.map Grid.ofRows
private theorem box27686_16_gram842_run32_eq : (box27686_16_gram842_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_16_gram842_run32 := by decide +kernel

private theorem box27686_16_gram842_run : box27686_16_gram840_right.bind (run row27686Orientation.signs 36 0x86b996b898b69675978387a19671867195417621983096b8867561759783857381732173807387a1867176213270983061a5817321738073a653765391436352a371437170313270) = box27686_16_gram842_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675978387a19671867195417621983096b8867561759783857381732173807387a1867176213270983061a5817321738073a653765391436352a371437170313270 box27686_16_gram842_run0_eq (box27686_16_gram842_run32_eq)

def box27686_16_gram842 : Tree 12 := .close 36 0x86b996b898b69675978387a19671867195417621983096b8867561759783857381732173807387a1867176213270983061a5817321738073a653765391436352a371437170313270
private theorem box27686_16_gram842_checked : box27686_16_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram842_run (by decide +kernel)

def box27686_16_gram840 : Tree 12 := .split 9 0x527387a15471537163208173607287a175a1 3 7 (81584725255150) box27686_16_gram841 box27686_16_gram842
private theorem box27686_16_gram840_checked : box27686_16_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram840_run box27686_16_gram840_left_eq box27686_16_gram840_right_eq box27686_16_gram841_checked box27686_16_gram842_checked

def box27686_16_gram836 : Tree 12 := .split 3 0x327076517031 1 10 (79948863757263) box27686_16_gram837 box27686_16_gram840
private theorem box27686_16_gram836_checked : box27686_16_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram834_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram836_run box27686_16_gram836_left_eq box27686_16_gram836_right_eq box27686_16_gram837_checked box27686_16_gram840_checked

def box27686_16_gram834 : Tree 12 := .split 2 0x92303270 1 7 (-33774600269927) box27686_16_gram835 box27686_16_gram836
private theorem box27686_16_gram834_checked : box27686_16_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram828_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram834_run box27686_16_gram834_left_eq box27686_16_gram834_right_eq box27686_16_gram835_checked box27686_16_gram836_checked

def box27686_16_gram828 : Tree 12 := .split 0 0x0 3 7 (75615993679327) box27686_16_gram829 box27686_16_gram834
theorem box27686_16_gram828_checked : box27686_16_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram827_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram828_run box27686_16_gram828_left_eq box27686_16_gram828_right_eq box27686_16_gram829_checked box27686_16_gram834_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
