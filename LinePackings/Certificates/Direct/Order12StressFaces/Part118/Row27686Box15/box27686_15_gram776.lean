module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram776_run : box27686_15_gram775_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram775_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram775_left

private def box27686_15_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram775_left 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram776_left : Option (Grid 12) := box27686_15_gram776_leftRows.map Grid.ofRows
private theorem box27686_15_gram776_left_eq : splitChild? row27686Orientation.signs box27686_15_gram775_left 0 0 3 7 (75275052380290) false = box27686_15_gram776_left := by decide +kernel

private def box27686_15_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram775_left 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram776_right : Option (Grid 12) := box27686_15_gram776_rightRows.map Grid.ofRows
private theorem box27686_15_gram776_right_eq : splitChild? row27686Orientation.signs box27686_15_gram775_left 0 0 3 7 (75275052380290) true = box27686_15_gram776_right := by decide +kernel

private def box27686_15_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram776_left.bind (run row27686Orientation.signs 14 0x3210213063203210213032108173217387a132102173213032102173))).map Grid.toRows)
private def box27686_15_gram777_run0 : Option (Grid 12) := box27686_15_gram777_run0Rows.map Grid.ofRows
private theorem box27686_15_gram777_run0_eq : (box27686_15_gram776_left.bind (run row27686Orientation.signs 14 0x3210213063203210213032108173217387a132102173213032102173)) = box27686_15_gram777_run0 := by decide +kernel

private theorem box27686_15_gram777_run : box27686_15_gram776_left.bind (run row27686Orientation.signs 14 0x3210213063203210213032108173217387a132102173213032102173) = box27686_15_gram777_run0 :=
  box27686_15_gram777_run0_eq

private def box27686_15_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram777_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram777_left : Option (Grid 12) := box27686_15_gram777_leftRows.map Grid.ofRows
private theorem box27686_15_gram777_left_eq : splitChild? row27686Orientation.signs box27686_15_gram777_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram777_left := by decide +kernel

private def box27686_15_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram777_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram777_right : Option (Grid 12) := box27686_15_gram777_rightRows.map Grid.ofRows
private theorem box27686_15_gram777_right_eq : splitChild? row27686Orientation.signs box27686_15_gram777_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram777_right := by decide +kernel

private def box27686_15_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram777_left.bind (run row27686Orientation.signs 32 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a184719840b794917481939783917387a184a19871973140319174849397838473a2735273817354715371437191803270983043a7807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_15_gram778_run0 : Option (Grid 12) := box27686_15_gram778_run0Rows.map Grid.ofRows
private theorem box27686_15_gram778_run0_eq : (box27686_15_gram777_left.bind (run row27686Orientation.signs 32 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a184719840b794917481939783917387a184a19871973140319174849397838473a2735273817354715371437191803270983043a7807387a175a1a471a3717031)) = box27686_15_gram778_run0 := by decide +kernel

private def box27686_15_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram778_run0.bind (run row27686Orientation.signs 32 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a1))).map Grid.toRows)
private def box27686_15_gram778_run32 : Option (Grid 12) := box27686_15_gram778_run32Rows.map Grid.ofRows
private theorem box27686_15_gram778_run32_eq : (box27686_15_gram778_run0.bind (run row27686Orientation.signs 32 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a1)) = box27686_15_gram778_run32 := by decide +kernel

private def box27686_15_gram778_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram778_run32.bind (run row27686Orientation.signs 32 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b78140819571))).map Grid.toRows)
private def box27686_15_gram778_run64 : Option (Grid 12) := box27686_15_gram778_run64Rows.map Grid.ofRows
private theorem box27686_15_gram778_run64_eq : (box27686_15_gram778_run32.bind (run row27686Orientation.signs 32 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b78140819571)) = box27686_15_gram778_run64 := by decide +kernel

private def box27686_15_gram778_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram778_run64.bind (run row27686Orientation.signs 8 0x52b3b253b562b532b2813270b398b198))).map Grid.toRows)
private def box27686_15_gram778_run96 : Option (Grid 12) := box27686_15_gram778_run96Rows.map Grid.ofRows
private theorem box27686_15_gram778_run96_eq : (box27686_15_gram778_run64.bind (run row27686Orientation.signs 8 0x52b3b253b562b532b2813270b398b198)) = box27686_15_gram778_run96 := by decide +kernel

private theorem box27686_15_gram778_run : box27686_15_gram777_left.bind (run row27686Orientation.signs 104 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a184719840b794917481939783917387a184a19871973140319174849397838473a2735273817354715371437191803270983043a7807387a175a1a471a3717031) = box27686_15_gram778_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a184719840b794917481939783917387a184a19871973140319174849397838473a2735273817354715371437191803270983043a7807387a175a1a471a3717031 box27686_15_gram778_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a1 box27686_15_gram778_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b78140819571 box27686_15_gram778_run64_eq (box27686_15_gram778_run96_eq)))

def box27686_15_gram778 : Tree 12 := .close 104 0x52b3b253b562b532b2813270b398b19852b67094b184917481939783b27382739173817387a1b2a1ba81b78140818741903184909840b398b198b597b1849174819397838173807387a1b781408195718471874195419031803184909840b198b1979174b1938193978391738173807387a1b78184719731903184909840b398b1849174b193819397839173807387a184719840b794917481939783917387a184a19871973140319174849397838473a2735273817354715371437191803270983043a7807387a175a1a471a3717031
private theorem box27686_15_gram778_checked : box27686_15_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram777_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram778_run (by decide +kernel)

private def box27686_15_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram777_right.bind (run row27686Orientation.signs 32 0x635286212130321061a5827352732130321086a58173a653635287a1857121306320321052738173607287a153712130321081732173765387a175a1a3717031))).map Grid.toRows)
private def box27686_15_gram779_run0 : Option (Grid 12) := box27686_15_gram779_run0Rows.map Grid.ofRows
private theorem box27686_15_gram779_run0_eq : (box27686_15_gram777_right.bind (run row27686Orientation.signs 32 0x635286212130321061a5827352732130321086a58173a653635287a1857121306320321052738173607287a153712130321081732173765387a175a1a3717031)) = box27686_15_gram779_run0 := by decide +kernel

private theorem box27686_15_gram779_run : box27686_15_gram777_right.bind (run row27686Orientation.signs 32 0x635286212130321061a5827352732130321086a58173a653635287a1857121306320321052738173607287a153712130321081732173765387a175a1a3717031) = box27686_15_gram779_run0 :=
  box27686_15_gram779_run0_eq

private def box27686_15_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram779_run0 0 0 1 10 (79518198899637) false).map Grid.toRows)
private def box27686_15_gram779_left : Option (Grid 12) := box27686_15_gram779_leftRows.map Grid.ofRows
private theorem box27686_15_gram779_left_eq : splitChild? row27686Orientation.signs box27686_15_gram779_run0 0 0 1 10 (79518198899637) false = box27686_15_gram779_left := by decide +kernel

private def box27686_15_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram779_run0 0 0 1 10 (79518198899637) true).map Grid.toRows)
private def box27686_15_gram779_right : Option (Grid 12) := box27686_15_gram779_rightRows.map Grid.ofRows
private theorem box27686_15_gram779_right_eq : splitChild? row27686Orientation.signs box27686_15_gram779_run0 0 0 1 10 (79518198899637) true = box27686_15_gram779_right := by decide +kernel

private def box27686_15_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram779_left.bind (run row27686Orientation.signs 20 0x71525286867582658573763287a1857163a8a6858573827352738173a653765387a185a175a1a371))).map Grid.toRows)
private def box27686_15_gram780_run0 : Option (Grid 12) := box27686_15_gram780_run0Rows.map Grid.ofRows
private theorem box27686_15_gram780_run0_eq : (box27686_15_gram779_left.bind (run row27686Orientation.signs 20 0x71525286867582658573763287a1857163a8a6858573827352738173a653765387a185a175a1a371)) = box27686_15_gram780_run0 := by decide +kernel

private theorem box27686_15_gram780_run : box27686_15_gram779_left.bind (run row27686Orientation.signs 20 0x71525286867582658573763287a1857163a8a6858573827352738173a653765387a185a175a1a371) = box27686_15_gram780_run0 :=
  box27686_15_gram780_run0_eq

def box27686_15_gram780 : Tree 12 := .close 20 0x71525286867582658573763287a1857163a8a6858573827352738173a653765387a185a175a1a371
private theorem box27686_15_gram780_checked : box27686_15_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram779_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram780_run (by decide +kernel)

private def box27686_15_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram779_right.bind (run row27686Orientation.signs 30 0x218661a5a685617585628671857182618621762161a5a6856175857382735273817387a15371762161a5a68585738173a653765387a185a175a1a371))).map Grid.toRows)
private def box27686_15_gram781_run0 : Option (Grid 12) := box27686_15_gram781_run0Rows.map Grid.ofRows
private theorem box27686_15_gram781_run0_eq : (box27686_15_gram779_right.bind (run row27686Orientation.signs 30 0x218661a5a685617585628671857182618621762161a5a6856175857382735273817387a15371762161a5a68585738173a653765387a185a175a1a371)) = box27686_15_gram781_run0 := by decide +kernel

private theorem box27686_15_gram781_run : box27686_15_gram779_right.bind (run row27686Orientation.signs 30 0x218661a5a685617585628671857182618621762161a5a6856175857382735273817387a15371762161a5a68585738173a653765387a185a175a1a371) = box27686_15_gram781_run0 :=
  box27686_15_gram781_run0_eq

def box27686_15_gram781 : Tree 12 := .close 30 0x218661a5a685617585628671857182618621762161a5a6856175857382735273817387a15371762161a5a68585738173a653765387a185a175a1a371
private theorem box27686_15_gram781_checked : box27686_15_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram779_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram781_run (by decide +kernel)

def box27686_15_gram779 : Tree 12 := .split 32 0x635286212130321061a5827352732130321086a58173a653635287a1857121306320321052738173607287a153712130321081732173765387a175a1a3717031 1 10 (79518198899637) box27686_15_gram780 box27686_15_gram781
private theorem box27686_15_gram779_checked : box27686_15_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram779_run box27686_15_gram779_left_eq box27686_15_gram779_right_eq box27686_15_gram780_checked box27686_15_gram781_checked

def box27686_15_gram777 : Tree 12 := .split 14 0x3210213063203210213032108173217387a132102173213032102173 1 7 (-33254500174424) box27686_15_gram778 box27686_15_gram779
private theorem box27686_15_gram777_checked : box27686_15_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram777_run box27686_15_gram777_left_eq box27686_15_gram777_right_eq box27686_15_gram778_checked box27686_15_gram779_checked

private theorem box27686_15_gram782_run : box27686_15_gram776_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram776_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram776_right

private def box27686_15_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram776_right 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram782_left : Option (Grid 12) := box27686_15_gram782_leftRows.map Grid.ofRows
private theorem box27686_15_gram782_left_eq : splitChild? row27686Orientation.signs box27686_15_gram776_right 0 0 1 7 (-33254500174424) false = box27686_15_gram782_left := by decide +kernel

private def box27686_15_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram776_right 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram782_right : Option (Grid 12) := box27686_15_gram782_rightRows.map Grid.ofRows
private theorem box27686_15_gram782_right_eq : splitChild? row27686Orientation.signs box27686_15_gram776_right 0 0 1 7 (-33254500174424) true = box27686_15_gram782_right := by decide +kernel

private def box27686_15_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram782_left.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b794917481939783918391738173807387a184719031984091748193978391738173984387a184a1403191748493819397838473a2732173914343713270983043a7807387a1a471a3717031))).map Grid.toRows)
private def box27686_15_gram783_run0 : Option (Grid 12) := box27686_15_gram783_run0Rows.map Grid.ofRows
private theorem box27686_15_gram783_run0_eq : (box27686_15_gram782_left.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b794917481939783918391738173807387a184719031984091748193978391738173984387a184a1403191748493819397838473a2732173914343713270983043a7807387a1a471a3717031)) = box27686_15_gram783_run0 := by decide +kernel

private def box27686_15_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram783_run0.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b79491748193978391839173))).map Grid.toRows)
private def box27686_15_gram783_run32 : Option (Grid 12) := box27686_15_gram783_run32Rows.map Grid.ofRows
private theorem box27686_15_gram783_run32_eq : (box27686_15_gram783_run0.bind (run row27686Orientation.signs 32 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b79491748193978391839173)) = box27686_15_gram783_run32 := by decide +kernel

private def box27686_15_gram783_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram783_run32.bind (run row27686Orientation.signs 21 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b072))).map Grid.toRows)
private def box27686_15_gram783_run64 : Option (Grid 12) := box27686_15_gram783_run64Rows.map Grid.ofRows
private theorem box27686_15_gram783_run64_eq : (box27686_15_gram783_run32.bind (run row27686Orientation.signs 21 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b072)) = box27686_15_gram783_run64 := by decide +kernel

private theorem box27686_15_gram783_run : box27686_15_gram782_left.bind (run row27686Orientation.signs 85 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b794917481939783918391738173807387a184719031984091748193978391738173984387a184a1403191748493819397838473a2732173914343713270983043a7807387a1a471a3717031) = box27686_15_gram783_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b794917481939783918391738173807387a184719031984091748193978391738173984387a184a1403191748493819397838473a2732173914343713270983043a7807387a1a471a3717031 box27686_15_gram783_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b79491748193978391839173 box27686_15_gram783_run32_eq (box27686_15_gram783_run64_eq))

def box27686_15_gram783 : Tree 12 := .close 85 0xb0848073b07287a1b781b281408184718731b4908490b1977184b084917481939783918382738173b07287a1b2a1ba81b781b48140818471874197318490b198b184917481939783b1839183b0838173807387a18731903184909840b398b794917481939783918391738173807387a184719031984091748193978391738173984387a184a1403191748493819397838473a2732173914343713270983043a7807387a1a471a3717031
private theorem box27686_15_gram783_checked : box27686_15_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram783_run (by decide +kernel)

private def box27686_15_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram782_right.bind (run row27686Orientation.signs 5 0x5371327075a176517031))).map Grid.toRows)
private def box27686_15_gram784_run0 : Option (Grid 12) := box27686_15_gram784_run0Rows.map Grid.ofRows
private theorem box27686_15_gram784_run0_eq : (box27686_15_gram782_right.bind (run row27686Orientation.signs 5 0x5371327075a176517031)) = box27686_15_gram784_run0 := by decide +kernel

private theorem box27686_15_gram784_run : box27686_15_gram782_right.bind (run row27686Orientation.signs 5 0x5371327075a176517031) = box27686_15_gram784_run0 :=
  box27686_15_gram784_run0_eq

private def box27686_15_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram784_run0 0 0 1 10 (79518198899637) false).map Grid.toRows)
private def box27686_15_gram784_left : Option (Grid 12) := box27686_15_gram784_leftRows.map Grid.ofRows
private theorem box27686_15_gram784_left_eq : splitChild? row27686Orientation.signs box27686_15_gram784_run0 0 0 1 10 (79518198899637) false = box27686_15_gram784_left := by decide +kernel

private def box27686_15_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram784_run0 0 0 1 10 (79518198899637) true).map Grid.toRows)
private def box27686_15_gram784_right : Option (Grid 12) := box27686_15_gram784_rightRows.map Grid.ofRows
private theorem box27686_15_gram784_right_eq : splitChild? row27686Orientation.signs box27686_15_gram784_run0 0 0 1 10 (79518198899637) true = box27686_15_gram784_right := by decide +kernel

private def box27686_15_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram784_left.bind (run row27686Orientation.signs 12 0x8571817387a15273817387a1537163208173607287a175a1))).map Grid.toRows)
private def box27686_15_gram785_run0 : Option (Grid 12) := box27686_15_gram785_run0Rows.map Grid.ofRows
private theorem box27686_15_gram785_run0_eq : (box27686_15_gram784_left.bind (run row27686Orientation.signs 12 0x8571817387a15273817387a1537163208173607287a175a1)) = box27686_15_gram785_run0 := by decide +kernel

private theorem box27686_15_gram785_run : box27686_15_gram784_left.bind (run row27686Orientation.signs 12 0x8571817387a15273817387a1537163208173607287a175a1) = box27686_15_gram785_run0 :=
  box27686_15_gram785_run0_eq

private def box27686_15_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram785_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram785_left : Option (Grid 12) := box27686_15_gram785_leftRows.map Grid.ofRows
private theorem box27686_15_gram785_left_eq : splitChild? row27686Orientation.signs box27686_15_gram785_run0 0 0 3 7 (81250885017276) false = box27686_15_gram785_left := by decide +kernel

private def box27686_15_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram785_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram785_right : Option (Grid 12) := box27686_15_gram785_rightRows.map Grid.ofRows
private theorem box27686_15_gram785_right_eq : splitChild? row27686Orientation.signs box27686_15_gram785_run0 0 0 3 7 (81250885017276) true = box27686_15_gram785_right := by decide +kernel

private def box27686_15_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram785_left.bind (run row27686Orientation.signs 24 0x765275327681528661758673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371))).map Grid.toRows)
private def box27686_15_gram786_run0 : Option (Grid 12) := box27686_15_gram786_run0Rows.map Grid.ofRows
private theorem box27686_15_gram786_run0_eq : (box27686_15_gram785_left.bind (run row27686Orientation.signs 24 0x765275327681528661758673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371)) = box27686_15_gram786_run0 := by decide +kernel

private theorem box27686_15_gram786_run : box27686_15_gram785_left.bind (run row27686Orientation.signs 24 0x765275327681528661758673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371) = box27686_15_gram786_run0 :=
  box27686_15_gram786_run0_eq

def box27686_15_gram786 : Tree 12 := .close 24 0x765275327681528661758673857382736352763287a1321063a886a5a6858573527381732173a65376536352a3715371
private theorem box27686_15_gram786_checked : box27686_15_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram785_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram786_run (by decide +kernel)

private def box27686_15_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram785_right.bind (run row27686Orientation.signs 28 0x5286857686736352763263a85286867382735273a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270))).map Grid.toRows)
private def box27686_15_gram787_run0 : Option (Grid 12) := box27686_15_gram787_run0Rows.map Grid.ofRows
private theorem box27686_15_gram787_run0_eq : (box27686_15_gram785_right.bind (run row27686Orientation.signs 28 0x5286857686736352763263a85286867382735273a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270)) = box27686_15_gram787_run0 := by decide +kernel

private theorem box27686_15_gram787_run : box27686_15_gram785_right.bind (run row27686Orientation.signs 28 0x5286857686736352763263a85286867382735273a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270) = box27686_15_gram787_run0 :=
  box27686_15_gram787_run0_eq

def box27686_15_gram787 : Tree 12 := .close 28 0x5286857686736352763263a85286867382735273a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270
private theorem box27686_15_gram787_checked : box27686_15_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram787_run (by decide +kernel)

def box27686_15_gram785 : Tree 12 := .split 12 0x8571817387a15273817387a1537163208173607287a175a1 3 7 (81250885017276) box27686_15_gram786 box27686_15_gram787
private theorem box27686_15_gram785_checked : box27686_15_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram784_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram785_run box27686_15_gram785_left_eq box27686_15_gram785_right_eq box27686_15_gram786_checked box27686_15_gram787_checked

private def box27686_15_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram784_right.bind (run row27686Orientation.signs 25 0x87a1817387a1817387a1983084a786a5527381738073a653635287a1857154715371632052738173607287a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram788_run0 : Option (Grid 12) := box27686_15_gram788_run0Rows.map Grid.ofRows
private theorem box27686_15_gram788_run0_eq : (box27686_15_gram784_right.bind (run row27686Orientation.signs 25 0x87a1817387a1817387a1983084a786a5527381738073a653635287a1857154715371632052738173607287a175a1a471a371)) = box27686_15_gram788_run0 := by decide +kernel

private theorem box27686_15_gram788_run : box27686_15_gram784_right.bind (run row27686Orientation.signs 25 0x87a1817387a1817387a1983084a786a5527381738073a653635287a1857154715371632052738173607287a175a1a471a371) = box27686_15_gram788_run0 :=
  box27686_15_gram788_run0_eq

private def box27686_15_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram788_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram788_left : Option (Grid 12) := box27686_15_gram788_leftRows.map Grid.ofRows
private theorem box27686_15_gram788_left_eq : splitChild? row27686Orientation.signs box27686_15_gram788_run0 0 0 3 7 (81250885017276) false = box27686_15_gram788_left := by decide +kernel

private def box27686_15_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram788_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram788_right : Option (Grid 12) := box27686_15_gram788_rightRows.map Grid.ofRows
private theorem box27686_15_gram788_right_eq : splitChild? row27686Orientation.signs box27686_15_gram788_run0 0 0 3 7 (81250885017276) true = box27686_15_gram788_right := by decide +kernel

private def box27686_15_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram788_left.bind (run row27686Orientation.signs 32 0x8076768586758765758360728562763287a176818671637182617621321063a861a5a68586756175857382735273817321738073a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270))).map Grid.toRows)
private def box27686_15_gram789_run0 : Option (Grid 12) := box27686_15_gram789_run0Rows.map Grid.ofRows
private theorem box27686_15_gram789_run0_eq : (box27686_15_gram788_left.bind (run row27686Orientation.signs 32 0x8076768586758765758360728562763287a176818671637182617621321063a861a5a68586756175857382735273817321738073a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270)) = box27686_15_gram789_run0 := by decide +kernel

private def box27686_15_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram789_run0.bind (run row27686Orientation.signs 12 0x8076768586758765758360728562763287a1768186716371))).map Grid.toRows)
private def box27686_15_gram789_run32 : Option (Grid 12) := box27686_15_gram789_run32Rows.map Grid.ofRows
private theorem box27686_15_gram789_run32_eq : (box27686_15_gram789_run0.bind (run row27686Orientation.signs 12 0x8076768586758765758360728562763287a1768186716371)) = box27686_15_gram789_run32 := by decide +kernel

private theorem box27686_15_gram789_run : box27686_15_gram788_left.bind (run row27686Orientation.signs 44 0x8076768586758765758360728562763287a176818671637182617621321063a861a5a68586756175857382735273817321738073a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270) = box27686_15_gram789_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8076768586758765758360728562763287a176818671637182617621321063a861a5a68586756175857382735273817321738073a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270 box27686_15_gram789_run0_eq (box27686_15_gram789_run32_eq)

def box27686_15_gram789 : Tree 12 := .close 44 0x8076768586758765758360728562763287a176818671637182617621321063a861a5a68586756175857382735273817321738073a6536352763287a1327063a886a5a685857352738173a65376536352a371537170313270
private theorem box27686_15_gram789_checked : box27686_15_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram789_run (by decide +kernel)

private def box27686_15_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram788_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a19671867195417621984096b861a5a68561759173217384a18671405176218490327061a5978385738173217380735073a65376536352a37170313270))).map Grid.toRows)
private def box27686_15_gram790_run0 : Option (Grid 12) := box27686_15_gram790_run0Rows.map Grid.ofRows
private theorem box27686_15_gram790_run0_eq : (box27686_15_gram788_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a19671867195417621984096b861a5a68561759173217384a18671405176218490327061a5978385738173217380735073a65376536352a37170313270)) = box27686_15_gram790_run0 := by decide +kernel

private def box27686_15_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram790_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375))).map Grid.toRows)
private def box27686_15_gram790_run32 : Option (Grid 12) := box27686_15_gram790_run32Rows.map Grid.ofRows
private theorem box27686_15_gram790_run32_eq : (box27686_15_gram790_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375)) = box27686_15_gram790_run32 := by decide +kernel

private theorem box27686_15_gram790_run : box27686_15_gram788_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b696756375978387a19671867195417621984096b861a5a68561759173217384a18671405176218490327061a5978385738173217380735073a65376536352a37170313270) = box27686_15_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b696756375978387a19671867195417621984096b861a5a68561759173217384a18671405176218490327061a5978385738173217380735073a65376536352a37170313270 box27686_15_gram790_run0_eq (box27686_15_gram790_run32_eq)

def box27686_15_gram790 : Tree 12 := .close 38 0x63b996b8b39898b696756375978387a19671867195417621984096b861a5a68561759173217384a18671405176218490327061a5978385738173217380735073a65376536352a37170313270
private theorem box27686_15_gram790_checked : box27686_15_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram788_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram790_run (by decide +kernel)

def box27686_15_gram788 : Tree 12 := .split 25 0x87a1817387a1817387a1983084a786a5527381738073a653635287a1857154715371632052738173607287a175a1a471a371 3 7 (81250885017276) box27686_15_gram789 box27686_15_gram790
private theorem box27686_15_gram788_checked : box27686_15_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram784_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram788_run box27686_15_gram788_left_eq box27686_15_gram788_right_eq box27686_15_gram789_checked box27686_15_gram790_checked

def box27686_15_gram784 : Tree 12 := .split 5 0x5371327075a176517031 1 10 (79518198899637) box27686_15_gram785 box27686_15_gram788
private theorem box27686_15_gram784_checked : box27686_15_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram784_run box27686_15_gram784_left_eq box27686_15_gram784_right_eq box27686_15_gram785_checked box27686_15_gram788_checked

def box27686_15_gram782 : Tree 12 := .split 0 0x0 1 7 (-33254500174424) box27686_15_gram783 box27686_15_gram784
private theorem box27686_15_gram782_checked : box27686_15_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram782_run box27686_15_gram782_left_eq box27686_15_gram782_right_eq box27686_15_gram783_checked box27686_15_gram784_checked

def box27686_15_gram776 : Tree 12 := .split 0 0x0 3 7 (75275052380290) box27686_15_gram777 box27686_15_gram782
theorem box27686_15_gram776_checked : box27686_15_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram775_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram776_run box27686_15_gram776_left_eq box27686_15_gram776_right_eq box27686_15_gram777_checked box27686_15_gram782_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
