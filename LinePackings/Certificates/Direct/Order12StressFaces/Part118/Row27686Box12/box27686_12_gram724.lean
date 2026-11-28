module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram723_left.bind (run row27686Orientation.signs 2 0x75a12130))).map Grid.toRows)
private def box27686_12_gram724_run0 : Option (Grid 12) := box27686_12_gram724_run0Rows.map Grid.ofRows
private theorem box27686_12_gram724_run0_eq : (box27686_12_gram723_left.bind (run row27686Orientation.signs 2 0x75a12130)) = box27686_12_gram724_run0 := by decide +kernel

private theorem box27686_12_gram724_run : box27686_12_gram723_left.bind (run row27686Orientation.signs 2 0x75a12130) = box27686_12_gram724_run0 :=
  box27686_12_gram724_run0_eq

private def box27686_12_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram724_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram724_left : Option (Grid 12) := box27686_12_gram724_leftRows.map Grid.ofRows
private theorem box27686_12_gram724_left_eq : splitChild? row27686Orientation.signs box27686_12_gram724_run0 0 0 3 7 (74256626509560) false = box27686_12_gram724_left := by decide +kernel

private def box27686_12_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram724_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram724_right : Option (Grid 12) := box27686_12_gram724_rightRows.map Grid.ofRows
private theorem box27686_12_gram724_right_eq : splitChild? row27686Orientation.signs box27686_12_gram724_run0 0 0 3 7 (74256626509560) true = box27686_12_gram724_right := by decide +kernel

private def box27686_12_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram724_left.bind (run row27686Orientation.signs 15 0x9830213032108173807387a1213032108173217387a12130321021737031))).map Grid.toRows)
private def box27686_12_gram725_run0 : Option (Grid 12) := box27686_12_gram725_run0Rows.map Grid.ofRows
private theorem box27686_12_gram725_run0_eq : (box27686_12_gram724_left.bind (run row27686Orientation.signs 15 0x9830213032108173807387a1213032108173217387a12130321021737031)) = box27686_12_gram725_run0 := by decide +kernel

private theorem box27686_12_gram725_run : box27686_12_gram724_left.bind (run row27686Orientation.signs 15 0x9830213032108173807387a1213032108173217387a12130321021737031) = box27686_12_gram725_run0 :=
  box27686_12_gram725_run0_eq

private def box27686_12_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram725_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram725_left : Option (Grid 12) := box27686_12_gram725_leftRows.map Grid.ofRows
private theorem box27686_12_gram725_left_eq : splitChild? row27686Orientation.signs box27686_12_gram725_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram725_left := by decide +kernel

private def box27686_12_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram725_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram725_right : Option (Grid 12) := box27686_12_gram725_rightRows.map Grid.ofRows
private theorem box27686_12_gram725_right_eq : splitChild? row27686Orientation.signs box27686_12_gram725_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram725_right := by decide +kernel

private def box27686_12_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram725_left.bind (run row27686Orientation.signs 32 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1987184719731903140319180917484938193978380739843914387a184a198715371437184909180983084a743a7917497838173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram726_run0 : Option (Grid 12) := box27686_12_gram726_run0Rows.map Grid.ofRows
private theorem box27686_12_gram726_run0_eq : (box27686_12_gram725_left.bind (run row27686Orientation.signs 32 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1987184719731903140319180917484938193978380739843914387a184a198715371437184909180983084a743a7917497838173807387a175a1a471a3717031)) = box27686_12_gram726_run0 := by decide +kernel

private def box27686_12_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram726_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1))).map Grid.toRows)
private def box27686_12_gram726_run32 : Option (Grid 12) := box27686_12_gram726_run32Rows.map Grid.ofRows
private theorem box27686_12_gram726_run32_eq : (box27686_12_gram726_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1)) = box27686_12_gram726_run32 := by decide +kernel

private def box27686_12_gram726_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram726_run32.bind (run row27686Orientation.signs 24 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871))).map Grid.toRows)
private def box27686_12_gram726_run64 : Option (Grid 12) := box27686_12_gram726_run64Rows.map Grid.ofRows
private theorem box27686_12_gram726_run64_eq : (box27686_12_gram726_run32.bind (run row27686Orientation.signs 24 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871)) = box27686_12_gram726_run64 := by decide +kernel

private theorem box27686_12_gram726_run : box27686_12_gram725_left.bind (run row27686Orientation.signs 88 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1987184719731903140319180917484938193978380739843914387a184a198715371437184909180983084a743a7917497838173807387a175a1a471a3717031) = box27686_12_gram726_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1987184719731903140319180917484938193978380739843914387a184a198715371437184909180983084a743a7917497838173807387a175a1a471a3717031 box27686_12_gram726_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1 box27686_12_gram726_run32_eq (box27686_12_gram726_run64_eq))

def box27686_12_gram726 : Tree 12 := .close 88 0xb265b253b562b532b2813210b398b198b59752b6b184819397839573827352739173217387a1b2a1ba81b781b5819871957185718741973184903210b198b184917481939783b183a273917381732173807387a190318031849098403210b398b79491748193978391732173807387a1987184719731903140319180917484938193978380739843914387a184a198715371437184909180983084a743a7917497838173807387a175a1a471a3717031
private theorem box27686_12_gram726_checked : box27686_12_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram725_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram726_run (by decide +kernel)

private def box27686_12_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram725_right.bind (run row27686Orientation.signs 32 0x81766175768381738763637276327681638786756175763287a18571321063a8a68585738173a6537653635287a1857186212130321086a561a58573827352738173a653635287a15371213063203210527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_12_gram727_run0 : Option (Grid 12) := box27686_12_gram727_run0Rows.map Grid.ofRows
private theorem box27686_12_gram727_run0_eq : (box27686_12_gram725_right.bind (run row27686Orientation.signs 32 0x81766175768381738763637276327681638786756175763287a18571321063a8a68585738173a6537653635287a1857186212130321086a561a58573827352738173a653635287a15371213063203210527381732173607287a175a1a37153717031)) = box27686_12_gram727_run0 := by decide +kernel

private def box27686_12_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram727_run0.bind (run row27686Orientation.signs 17 0x81766175768381738763637276327681638786756175763287a18571321063a8a685))).map Grid.toRows)
private def box27686_12_gram727_run32 : Option (Grid 12) := box27686_12_gram727_run32Rows.map Grid.ofRows
private theorem box27686_12_gram727_run32_eq : (box27686_12_gram727_run0.bind (run row27686Orientation.signs 17 0x81766175768381738763637276327681638786756175763287a18571321063a8a685)) = box27686_12_gram727_run32 := by decide +kernel

private theorem box27686_12_gram727_run : box27686_12_gram725_right.bind (run row27686Orientation.signs 49 0x81766175768381738763637276327681638786756175763287a18571321063a8a68585738173a6537653635287a1857186212130321086a561a58573827352738173a653635287a15371213063203210527381732173607287a175a1a37153717031) = box27686_12_gram727_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x81766175768381738763637276327681638786756175763287a18571321063a8a68585738173a6537653635287a1857186212130321086a561a58573827352738173a653635287a15371213063203210527381732173607287a175a1a37153717031 box27686_12_gram727_run0_eq (box27686_12_gram727_run32_eq)

def box27686_12_gram727 : Tree 12 := .close 49 0x81766175768381738763637276327681638786756175763287a18571321063a8a68585738173a6537653635287a1857186212130321086a561a58573827352738173a653635287a15371213063203210527381732173607287a175a1a37153717031
private theorem box27686_12_gram727_checked : box27686_12_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram727_run (by decide +kernel)

def box27686_12_gram725 : Tree 12 := .split 15 0x9830213032108173807387a1213032108173217387a12130321021737031 1 7 (-31696927363953) box27686_12_gram726 box27686_12_gram727
private theorem box27686_12_gram725_checked : box27686_12_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram725_run box27686_12_gram725_left_eq box27686_12_gram725_right_eq box27686_12_gram726_checked box27686_12_gram727_checked

private def box27686_12_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram724_right.bind (run row27686Orientation.signs 2 0x32102173))).map Grid.toRows)
private def box27686_12_gram728_run0 : Option (Grid 12) := box27686_12_gram728_run0Rows.map Grid.ofRows
private theorem box27686_12_gram728_run0_eq : (box27686_12_gram724_right.bind (run row27686Orientation.signs 2 0x32102173)) = box27686_12_gram728_run0 := by decide +kernel

private theorem box27686_12_gram728_run : box27686_12_gram724_right.bind (run row27686Orientation.signs 2 0x32102173) = box27686_12_gram728_run0 :=
  box27686_12_gram728_run0_eq

private def box27686_12_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram728_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram728_left : Option (Grid 12) := box27686_12_gram728_leftRows.map Grid.ofRows
private theorem box27686_12_gram728_left_eq : splitChild? row27686Orientation.signs box27686_12_gram728_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram728_left := by decide +kernel

private def box27686_12_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram728_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram728_right : Option (Grid 12) := box27686_12_gram728_rightRows.map Grid.ofRows
private theorem box27686_12_gram728_right_eq : splitChild? row27686Orientation.signs box27686_12_gram728_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram728_right := by decide +kernel

private def box27686_12_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram728_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b19381939783918391738173807387a140819871847197319174819397839173817387a184a198409174849381939783847391434371983043a7807387a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram729_run0 : Option (Grid 12) := box27686_12_gram729_run0Rows.map Grid.ofRows
private theorem box27686_12_gram729_run0_eq : (box27686_12_gram728_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b19381939783918391738173807387a140819871847197319174819397839173817387a184a198409174849381939783847391434371983043a7807387a1a471a3717031)) = box27686_12_gram729_run0 := by decide +kernel

private def box27686_12_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram729_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b1938193))).map Grid.toRows)
private def box27686_12_gram729_run32 : Option (Grid 12) := box27686_12_gram729_run32Rows.map Grid.ofRows
private theorem box27686_12_gram729_run32_eq : (box27686_12_gram729_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b1938193)) = box27686_12_gram729_run32 := by decide +kernel

private def box27686_12_gram729_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram729_run32.bind (run row27686Orientation.signs 5 0x90b88073b07287a1b2a1))).map Grid.toRows)
private def box27686_12_gram729_run64 : Option (Grid 12) := box27686_12_gram729_run64Rows.map Grid.ofRows
private theorem box27686_12_gram729_run64_eq : (box27686_12_gram729_run32.bind (run row27686Orientation.signs 5 0x90b88073b07287a1b2a1)) = box27686_12_gram729_run64 := by decide +kernel

private theorem box27686_12_gram729_run : box27686_12_gram728_left.bind (run row27686Orientation.signs 69 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b19381939783918391738173807387a140819871847197319174819397839173817387a184a198409174849381939783847391434371983043a7807387a1a471a3717031) = box27686_12_gram729_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b19381939783918391738173807387a140819871847197319174819397839173817387a184a198409174849381939783847391434371983043a7807387a1a471a3717031 box27686_12_gram729_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b1938193 box27686_12_gram729_run32_eq (box27686_12_gram729_run64_eq))

def box27686_12_gram729 : Tree 12 := .close 69 0x90b88073b07287a1b2a1ba81b78170319840b198b1977194917481939783b1839183a2738173807387a1b781a38140818471973187319031803184909840b398b794b1849174b19381939783918391738173807387a140819871847197319174819397839173817387a184a198409174849381939783847391434371983043a7807387a1a471a3717031
private theorem box27686_12_gram729_checked : box27686_12_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram729_run (by decide +kernel)

private def box27686_12_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram728_right.bind (run row27686Orientation.signs 19 0x321060722130321081737653213063203210607287a15371213032108173217387a175a17031))).map Grid.toRows)
private def box27686_12_gram730_run0 : Option (Grid 12) := box27686_12_gram730_run0Rows.map Grid.ofRows
private theorem box27686_12_gram730_run0_eq : (box27686_12_gram728_right.bind (run row27686Orientation.signs 19 0x321060722130321081737653213063203210607287a15371213032108173217387a175a17031)) = box27686_12_gram730_run0 := by decide +kernel

private theorem box27686_12_gram730_run : box27686_12_gram728_right.bind (run row27686Orientation.signs 19 0x321060722130321081737653213063203210607287a15371213032108173217387a175a17031) = box27686_12_gram730_run0 :=
  box27686_12_gram730_run0_eq

private def box27686_12_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram730_run0 0 0 1 10 (78228204475852) false).map Grid.toRows)
private def box27686_12_gram730_left : Option (Grid 12) := box27686_12_gram730_leftRows.map Grid.ofRows
private theorem box27686_12_gram730_left_eq : splitChild? row27686Orientation.signs box27686_12_gram730_run0 0 0 1 10 (78228204475852) false = box27686_12_gram730_left := by decide +kernel

private def box27686_12_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram730_run0 0 0 1 10 (78228204475852) true).map Grid.toRows)
private def box27686_12_gram730_right : Option (Grid 12) := box27686_12_gram730_rightRows.map Grid.ofRows
private theorem box27686_12_gram730_right_eq : splitChild? row27686Orientation.signs box27686_12_gram730_run0 0 0 1 10 (78228204475852) true = box27686_12_gram730_right := by decide +kernel

private def box27686_12_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram730_left.bind (run row27686Orientation.signs 32 0x76838763637276327681637176216387618761758673763287a163a886a5a68585738173a65376538672635287a185715371827352738173765387a175a1a3716320))).map Grid.toRows)
private def box27686_12_gram731_run0 : Option (Grid 12) := box27686_12_gram731_run0Rows.map Grid.ofRows
private theorem box27686_12_gram731_run0_eq : (box27686_12_gram730_left.bind (run row27686Orientation.signs 32 0x76838763637276327681637176216387618761758673763287a163a886a5a68585738173a65376538672635287a185715371827352738173765387a175a1a3716320)) = box27686_12_gram731_run0 := by decide +kernel

private def box27686_12_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram731_run0.bind (run row27686Orientation.signs 1 0x7683))).map Grid.toRows)
private def box27686_12_gram731_run32 : Option (Grid 12) := box27686_12_gram731_run32Rows.map Grid.ofRows
private theorem box27686_12_gram731_run32_eq : (box27686_12_gram731_run0.bind (run row27686Orientation.signs 1 0x7683)) = box27686_12_gram731_run32 := by decide +kernel

private theorem box27686_12_gram731_run : box27686_12_gram730_left.bind (run row27686Orientation.signs 33 0x76838763637276327681637176216387618761758673763287a163a886a5a68585738173a65376538672635287a185715371827352738173765387a175a1a3716320) = box27686_12_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x76838763637276327681637176216387618761758673763287a163a886a5a68585738173a65376538672635287a185715371827352738173765387a175a1a3716320 box27686_12_gram731_run0_eq (box27686_12_gram731_run32_eq)

def box27686_12_gram731 : Tree 12 := .close 33 0x76838763637276327681637176216387618761758673763287a163a886a5a68585738173a65376538672635287a185715371827352738173765387a175a1a3716320
private theorem box27686_12_gram731_checked : box27686_12_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram730_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram731_run (by decide +kernel)

private def box27686_12_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram730_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861a5a6856175978385738173807386718571405176218490984061a5a6537653635287a184a154715371405184a7527381738073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram732_run0 : Option (Grid 12) := box27686_12_gram732_run0Rows.map Grid.ofRows
private theorem box27686_12_gram732_run0_eq : (box27686_12_gram730_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861a5a6856175978385738173807386718571405176218490984061a5a6537653635287a184a154715371405184a7527381738073507387a175a154a1a471a371)) = box27686_12_gram732_run0 := by decide +kernel

private def box27686_12_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram732_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6967186717621984096b8))).map Grid.toRows)
private def box27686_12_gram732_run32 : Option (Grid 12) := box27686_12_gram732_run32Rows.map Grid.ofRows
private theorem box27686_12_gram732_run32_eq : (box27686_12_gram732_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6967186717621984096b8)) = box27686_12_gram732_run32 := by decide +kernel

private theorem box27686_12_gram732_run : box27686_12_gram730_right.bind (run row27686Orientation.signs 40 0x86b996b898b6967186717621984096b861a5a6856175978385738173807386718571405176218490984061a5a6537653635287a184a154715371405184a7527381738073507387a175a154a1a471a371) = box27686_12_gram732_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6967186717621984096b861a5a6856175978385738173807386718571405176218490984061a5a6537653635287a184a154715371405184a7527381738073507387a175a154a1a471a371 box27686_12_gram732_run0_eq (box27686_12_gram732_run32_eq)

def box27686_12_gram732 : Tree 12 := .close 40 0x86b996b898b6967186717621984096b861a5a6856175978385738173807386718571405176218490984061a5a6537653635287a184a154715371405184a7527381738073507387a175a154a1a471a371
private theorem box27686_12_gram732_checked : box27686_12_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram730_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram732_run (by decide +kernel)

def box27686_12_gram730 : Tree 12 := .split 19 0x321060722130321081737653213063203210607287a15371213032108173217387a175a17031 1 10 (78228204475852) box27686_12_gram731 box27686_12_gram732
private theorem box27686_12_gram730_checked : box27686_12_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram728_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram730_run box27686_12_gram730_left_eq box27686_12_gram730_right_eq box27686_12_gram731_checked box27686_12_gram732_checked

def box27686_12_gram728 : Tree 12 := .split 2 0x32102173 1 7 (-31696927363953) box27686_12_gram729 box27686_12_gram730
private theorem box27686_12_gram728_checked : box27686_12_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram724_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram728_run box27686_12_gram728_left_eq box27686_12_gram728_right_eq box27686_12_gram729_checked box27686_12_gram730_checked

def box27686_12_gram724 : Tree 12 := .split 2 0x75a12130 3 7 (74256626509560) box27686_12_gram725 box27686_12_gram728
theorem box27686_12_gram724_checked : box27686_12_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram724_run box27686_12_gram724_left_eq box27686_12_gram724_right_eq box27686_12_gram725_checked box27686_12_gram728_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
