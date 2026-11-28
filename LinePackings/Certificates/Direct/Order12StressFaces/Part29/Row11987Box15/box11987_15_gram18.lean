module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds

/-! # Gram checks for row 11987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram12_right.bind (run row11987Orientation.signs 4 0xb085a085b0758750))).map Grid.toRows)
private def box11987_15_gram18_run0 : Option (Grid 12) := box11987_15_gram18_run0Rows.map Grid.ofRows
private theorem box11987_15_gram18_run0_eq : (box11987_15_gram12_right.bind (run row11987Orientation.signs 4 0xb085a085b0758750)) = box11987_15_gram18_run0 := by decide +kernel

private theorem box11987_15_gram18_run : box11987_15_gram12_right.bind (run row11987Orientation.signs 4 0xb085a085b0758750) = box11987_15_gram18_run0 :=
  box11987_15_gram18_run0_eq

private def box11987_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram18_run0 0 0 0 7 (97366419391759) false).map Grid.toRows)
private def box11987_15_gram18_left : Option (Grid 12) := box11987_15_gram18_leftRows.map Grid.ofRows
private theorem box11987_15_gram18_left_eq : splitChild? row11987Orientation.signs box11987_15_gram18_run0 0 0 0 7 (97366419391759) false = box11987_15_gram18_left := by decide +kernel

private def box11987_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram18_run0 0 0 0 7 (97366419391759) true).map Grid.toRows)
private def box11987_15_gram18_right : Option (Grid 12) := box11987_15_gram18_rightRows.map Grid.ofRows
private theorem box11987_15_gram18_right_eq : splitChild? row11987Orientation.signs box11987_15_gram18_run0 0 0 0 7 (97366419391759) true = box11987_15_gram18_right := by decide +kernel

private def box11987_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram18_left.bind (run row11987Orientation.signs 3 0xa07440717130))).map Grid.toRows)
private def box11987_15_gram19_run0 : Option (Grid 12) := box11987_15_gram19_run0Rows.map Grid.ofRows
private theorem box11987_15_gram19_run0_eq : (box11987_15_gram18_left.bind (run row11987Orientation.signs 3 0xa07440717130)) = box11987_15_gram19_run0 := by decide +kernel

private theorem box11987_15_gram19_run : box11987_15_gram18_left.bind (run row11987Orientation.signs 3 0xa07440717130) = box11987_15_gram19_run0 :=
  box11987_15_gram19_run0_eq

private def box11987_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram19_run0 0 0 0 5 (92944708016892) false).map Grid.toRows)
private def box11987_15_gram19_left : Option (Grid 12) := box11987_15_gram19_leftRows.map Grid.ofRows
private theorem box11987_15_gram19_left_eq : splitChild? row11987Orientation.signs box11987_15_gram19_run0 0 0 0 5 (92944708016892) false = box11987_15_gram19_left := by decide +kernel

private def box11987_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram19_run0 0 0 0 5 (92944708016892) true).map Grid.toRows)
private def box11987_15_gram19_right : Option (Grid 12) := box11987_15_gram19_rightRows.map Grid.ofRows
private theorem box11987_15_gram19_right_eq : splitChild? row11987Orientation.signs box11987_15_gram19_run0 0 0 0 5 (92944708016892) true = box11987_15_gram19_right := by decide +kernel

private def box11987_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram19_left.bind (run row11987Orientation.signs 32 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b05470546072407176b054702170b850b4507450b150713051b787b5b07590a451745074a954b054705440715470b170b850b4507450b130b075b05454a0b450b0a5a07554a05140))).map Grid.toRows)
private def box11987_15_gram20_run0 : Option (Grid 12) := box11987_15_gram20_run0Rows.map Grid.ofRows
private theorem box11987_15_gram20_run0_eq : (box11987_15_gram19_left.bind (run row11987Orientation.signs 32 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b05470546072407176b054702170b850b4507450b150713051b787b5b07590a451745074a954b054705440715470b170b850b4507450b130b075b05454a0b450b0a5a07554a05140)) = box11987_15_gram20_run0 := by decide +kernel

private def box11987_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram20_run0.bind (run row11987Orientation.signs 32 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b054705460724071))).map Grid.toRows)
private def box11987_15_gram20_run32 : Option (Grid 12) := box11987_15_gram20_run32Rows.map Grid.ofRows
private theorem box11987_15_gram20_run32_eq : (box11987_15_gram20_run0.bind (run row11987Orientation.signs 32 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b054705460724071)) = box11987_15_gram20_run32 := by decide +kernel

private def box11987_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram20_run32.bind (run row11987Orientation.signs 31 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074))).map Grid.toRows)
private def box11987_15_gram20_run64 : Option (Grid 12) := box11987_15_gram20_run64Rows.map Grid.ofRows
private theorem box11987_15_gram20_run64_eq : (box11987_15_gram20_run32.bind (run row11987Orientation.signs 31 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074)) = box11987_15_gram20_run64 := by decide +kernel

private theorem box11987_15_gram20_run : box11987_15_gram19_left.bind (run row11987Orientation.signs 95 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b05470546072407176b054702170b850b4507450b150713051b787b5b07590a451745074a954b054705440715470b170b850b4507450b130b075b05454a0b450b0a5a07554a05140) = box11987_15_gram20_run64 :=
  run_from_eq row11987Orientation.signs 32 63 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b05470546072407176b054702170b850b4507450b150713051b787b5b07590a451745074a954b054705440715470b170b850b4507450b130b075b05454a0b450b0a5a07554a05140 box11987_15_gram20_run0_eq (run_from_eq row11987Orientation.signs 32 31 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b054705460724071 box11987_15_gram20_run32_eq (box11987_15_gram20_run64_eq))

def box11987_15_gram20 : Tree 12 := .close 95 0x80948073907290626052974265b14271405192a06170a25072504250b1502150a94097407130a0b792b690b687b5a0b597858475b075b9a4908451745074b154b0547054807360b261726072b4517251405176b054705170b8507450b250b15021507130612051b7b27687b58475b07551745074b154b05470546072407176b054702170b850b4507450b150713051b787b5b07590a451745074a954b054705440715470b170b850b4507450b130b075b05454a0b450b0a5a07554a05140
private theorem box11987_15_gram20_checked : box11987_15_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram20_run (by decide +kernel)

private def box11987_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram19_right.bind (run row11987Orientation.signs 7 0xa98090a4b085a085a87554808750))).map Grid.toRows)
private def box11987_15_gram21_run0 : Option (Grid 12) := box11987_15_gram21_run0Rows.map Grid.ofRows
private theorem box11987_15_gram21_run0_eq : (box11987_15_gram19_right.bind (run row11987Orientation.signs 7 0xa98090a4b085a085a87554808750)) = box11987_15_gram21_run0 := by decide +kernel

private theorem box11987_15_gram21_run : box11987_15_gram19_right.bind (run row11987Orientation.signs 7 0xa98090a4b085a085a87554808750) = box11987_15_gram21_run0 :=
  box11987_15_gram21_run0_eq

private def box11987_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram21_run0 0 0 0 7 (86764330089281) false).map Grid.toRows)
private def box11987_15_gram21_left : Option (Grid 12) := box11987_15_gram21_leftRows.map Grid.ofRows
private theorem box11987_15_gram21_left_eq : splitChild? row11987Orientation.signs box11987_15_gram21_run0 0 0 0 7 (86764330089281) false = box11987_15_gram21_left := by decide +kernel

private def box11987_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram21_run0 0 0 0 7 (86764330089281) true).map Grid.toRows)
private def box11987_15_gram21_right : Option (Grid 12) := box11987_15_gram21_rightRows.map Grid.ofRows
private theorem box11987_15_gram21_right_eq : splitChild? row11987Orientation.signs box11987_15_gram21_run0 0 0 0 7 (86764330089281) true = box11987_15_gram21_right := by decide +kernel

private def box11987_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram21_left.bind (run row11987Orientation.signs 8 0x8254847054ba4071b470427071307620))).map Grid.toRows)
private def box11987_15_gram22_run0 : Option (Grid 12) := box11987_15_gram22_run0Rows.map Grid.ofRows
private theorem box11987_15_gram22_run0_eq : (box11987_15_gram21_left.bind (run row11987Orientation.signs 8 0x8254847054ba4071b470427071307620)) = box11987_15_gram22_run0 := by decide +kernel

private theorem box11987_15_gram22_run : box11987_15_gram21_left.bind (run row11987Orientation.signs 8 0x8254847054ba4071b470427071307620) = box11987_15_gram22_run0 :=
  box11987_15_gram22_run0_eq

private def box11987_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram22_run0 0 0 0 5 (103456097360774) false).map Grid.toRows)
private def box11987_15_gram22_left : Option (Grid 12) := box11987_15_gram22_leftRows.map Grid.ofRows
private theorem box11987_15_gram22_left_eq : splitChild? row11987Orientation.signs box11987_15_gram22_run0 0 0 0 5 (103456097360774) false = box11987_15_gram22_left := by decide +kernel

private def box11987_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram22_run0 0 0 0 5 (103456097360774) true).map Grid.toRows)
private def box11987_15_gram22_right : Option (Grid 12) := box11987_15_gram22_rightRows.map Grid.ofRows
private theorem box11987_15_gram22_right_eq : splitChild? row11987Orientation.signs box11987_15_gram22_run0 0 0 0 5 (103456097360774) true = box11987_15_gram22_right := by decide +kernel

private def box11987_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram22_left.bind (run row11987Orientation.signs 32 0x409890b68475b9a46074b0548073875360b2405176b054705170b4507450b25064205310b276b0755174b05460724071b4705470537042707450725042505120))).map Grid.toRows)
private def box11987_15_gram23_run0 : Option (Grid 12) := box11987_15_gram23_run0Rows.map Grid.ofRows
private theorem box11987_15_gram23_run0_eq : (box11987_15_gram22_left.bind (run row11987Orientation.signs 32 0x409890b68475b9a46074b0548073875360b2405176b054705170b4507450b25064205310b276b0755174b05460724071b4705470537042707450725042505120)) = box11987_15_gram23_run0 := by decide +kernel

private theorem box11987_15_gram23_run : box11987_15_gram22_left.bind (run row11987Orientation.signs 32 0x409890b68475b9a46074b0548073875360b2405176b054705170b4507450b25064205310b276b0755174b05460724071b4705470537042707450725042505120) = box11987_15_gram23_run0 :=
  box11987_15_gram23_run0_eq

def box11987_15_gram23 : Tree 12 := .close 32 0x409890b68475b9a46074b0548073875360b2405176b054705170b4507450b25064205310b276b0755174b05460724071b4705470537042707450725042505120
private theorem box11987_15_gram23_checked : box11987_15_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram23_run (by decide +kernel)

private def box11987_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram22_right.bind (run row11987Orientation.signs 18 0x9052904242712170429892b6b985b285928572859580825095a8b8759084807387508450))).map Grid.toRows)
private def box11987_15_gram24_run0 : Option (Grid 12) := box11987_15_gram24_run0Rows.map Grid.ofRows
private theorem box11987_15_gram24_run0_eq : (box11987_15_gram22_right.bind (run row11987Orientation.signs 18 0x9052904242712170429892b6b985b285928572859580825095a8b8759084807387508450)) = box11987_15_gram24_run0 := by decide +kernel

private theorem box11987_15_gram24_run : box11987_15_gram22_right.bind (run row11987Orientation.signs 18 0x9052904242712170429892b6b985b285928572859580825095a8b8759084807387508450) = box11987_15_gram24_run0 :=
  box11987_15_gram24_run0_eq

def box11987_15_gram24 : Tree 12 := .close 18 0x9052904242712170429892b6b985b285928572859580825095a8b8759084807387508450
private theorem box11987_15_gram24_checked : box11987_15_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram24_run (by decide +kernel)

def box11987_15_gram22 : Tree 12 := .split 8 0x8254847054ba4071b470427071307620 0 5 (103456097360774) box11987_15_gram23 box11987_15_gram24
private theorem box11987_15_gram22_checked : box11987_15_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram22_run box11987_15_gram22_left_eq box11987_15_gram22_right_eq box11987_15_gram23_checked box11987_15_gram24_checked

private def box11987_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram21_right.bind (run row11987Orientation.signs 19 0x82a59084847043708450a250431095a853a8b875a87590a4a074807342714071517087507130))).map Grid.toRows)
private def box11987_15_gram25_run0 : Option (Grid 12) := box11987_15_gram25_run0Rows.map Grid.ofRows
private theorem box11987_15_gram25_run0_eq : (box11987_15_gram21_right.bind (run row11987Orientation.signs 19 0x82a59084847043708450a250431095a853a8b875a87590a4a074807342714071517087507130)) = box11987_15_gram25_run0 := by decide +kernel

private theorem box11987_15_gram25_run : box11987_15_gram21_right.bind (run row11987Orientation.signs 19 0x82a59084847043708450a250431095a853a8b875a87590a4a074807342714071517087507130) = box11987_15_gram25_run0 :=
  box11987_15_gram25_run0_eq

private def box11987_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram25_run0 0 0 0 5 (103456097360774) false).map Grid.toRows)
private def box11987_15_gram25_left : Option (Grid 12) := box11987_15_gram25_leftRows.map Grid.ofRows
private theorem box11987_15_gram25_left_eq : splitChild? row11987Orientation.signs box11987_15_gram25_run0 0 0 0 5 (103456097360774) false = box11987_15_gram25_left := by decide +kernel

private def box11987_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram25_run0 0 0 0 5 (103456097360774) true).map Grid.toRows)
private def box11987_15_gram25_right : Option (Grid 12) := box11987_15_gram25_rightRows.map Grid.ofRows
private theorem box11987_15_gram25_right_eq : splitChild? row11987Orientation.signs box11987_15_gram25_run0 0 0 0 5 (103456097360774) true = box11987_15_gram25_right := by decide +kernel

private def box11987_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram25_left.bind (run row11987Orientation.signs 32 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780a9409740439891a4a9839783905293424298a3b792b6b985b375a1724271958032702170b4505310b28592857285a07593849084517454a095808450a2508250))).map Grid.toRows)
private def box11987_15_gram26_run0 : Option (Grid 12) := box11987_15_gram26_run0Rows.map Grid.ofRows
private theorem box11987_15_gram26_run0_eq : (box11987_15_gram25_left.bind (run row11987Orientation.signs 32 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780a9409740439891a4a9839783905293424298a3b792b6b985b375a1724271958032702170b4505310b28592857285a07593849084517454a095808450a2508250)) = box11987_15_gram26_run0 := by decide +kernel

private def box11987_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram26_run0.bind (run row11987Orientation.signs 16 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780))).map Grid.toRows)
private def box11987_15_gram26_run32 : Option (Grid 12) := box11987_15_gram26_run32Rows.map Grid.ofRows
private theorem box11987_15_gram26_run32_eq : (box11987_15_gram26_run0.bind (run row11987Orientation.signs 16 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780)) = box11987_15_gram26_run32 := by decide +kernel

private theorem box11987_15_gram26_run : box11987_15_gram25_left.bind (run row11987Orientation.signs 48 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780a9409740439891a4a9839783905293424298a3b792b6b985b375a1724271958032702170b4505310b28592857285a07593849084517454a095808450a2508250) = box11987_15_gram26_run32 :=
  run_from_eq row11987Orientation.signs 32 16 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780a9409740439891a4a9839783905293424298a3b792b6b985b375a1724271958032702170b4505310b28592857285a07593849084517454a095808450a2508250 box11987_15_gram26_run0_eq (box11987_15_gram26_run32_eq)

def box11987_15_gram26 : Tree 12 := .close 48 0x10b7b1a7b0a5b085b1a4a194a0948094a9839172907290529742934292719780a9409740439891a4a9839783905293424298a3b792b6b985b375a1724271958032702170b4505310b28592857285a07593849084517454a095808450a2508250
private theorem box11987_15_gram26_checked : box11987_15_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram26_run (by decide +kernel)

private def box11987_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram25_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285a085b875b0759580875084508250))).map Grid.toRows)
private def box11987_15_gram27_run0 : Option (Grid 12) := box11987_15_gram27_run0Rows.map Grid.ofRows
private theorem box11987_15_gram27_run0_eq : (box11987_15_gram25_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285a085b875b0759580875084508250)) = box11987_15_gram27_run0 := by decide +kernel

private theorem box11987_15_gram27_run : box11987_15_gram25_right.bind (run row11987Orientation.signs 15 0x54a054204298a0b792b6b985b2859285a085b875b0759580875084508250) = box11987_15_gram27_run0 :=
  box11987_15_gram27_run0_eq

def box11987_15_gram27 : Tree 12 := .close 15 0x54a054204298a0b792b6b985b2859285a085b875b0759580875084508250
private theorem box11987_15_gram27_checked : box11987_15_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram27_run (by decide +kernel)

def box11987_15_gram25 : Tree 12 := .split 19 0x82a59084847043708450a250431095a853a8b875a87590a4a074807342714071517087507130 0 5 (103456097360774) box11987_15_gram26 box11987_15_gram27
private theorem box11987_15_gram25_checked : box11987_15_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram25_run box11987_15_gram25_left_eq box11987_15_gram25_right_eq box11987_15_gram26_checked box11987_15_gram27_checked

def box11987_15_gram21 : Tree 12 := .split 7 0xa98090a4b085a085a87554808750 0 7 (86764330089281) box11987_15_gram22 box11987_15_gram25
private theorem box11987_15_gram21_checked : box11987_15_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram21_run box11987_15_gram21_left_eq box11987_15_gram21_right_eq box11987_15_gram22_checked box11987_15_gram25_checked

def box11987_15_gram19 : Tree 12 := .split 3 0xa07440717130 0 5 (92944708016892) box11987_15_gram20 box11987_15_gram21
private theorem box11987_15_gram19_checked : box11987_15_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram19_run box11987_15_gram19_left_eq box11987_15_gram19_right_eq box11987_15_gram20_checked box11987_15_gram21_checked

private def box11987_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram18_right.bind (run row11987Orientation.signs 6 0x427140713270517072307130))).map Grid.toRows)
private def box11987_15_gram28_run0 : Option (Grid 12) := box11987_15_gram28_run0Rows.map Grid.ofRows
private theorem box11987_15_gram28_run0_eq : (box11987_15_gram18_right.bind (run row11987Orientation.signs 6 0x427140713270517072307130)) = box11987_15_gram28_run0 := by decide +kernel

private theorem box11987_15_gram28_run : box11987_15_gram18_right.bind (run row11987Orientation.signs 6 0x427140713270517072307130) = box11987_15_gram28_run0 :=
  box11987_15_gram28_run0_eq

private def box11987_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram28_run0 0 0 0 5 (92944708016892) false).map Grid.toRows)
private def box11987_15_gram28_left : Option (Grid 12) := box11987_15_gram28_leftRows.map Grid.ofRows
private theorem box11987_15_gram28_left_eq : splitChild? row11987Orientation.signs box11987_15_gram28_run0 0 0 0 5 (92944708016892) false = box11987_15_gram28_left := by decide +kernel

private def box11987_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram28_run0 0 0 0 5 (92944708016892) true).map Grid.toRows)
private def box11987_15_gram28_right : Option (Grid 12) := box11987_15_gram28_rightRows.map Grid.ofRows
private theorem box11987_15_gram28_right_eq : splitChild? row11987Orientation.signs box11987_15_gram28_run0 0 0 0 5 (92944708016892) true = box11987_15_gram28_right := by decide +kernel

private def box11987_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram28_left.bind (run row11987Orientation.signs 6 0xb3755310517454a0a0b7b075))).map Grid.toRows)
private def box11987_15_gram29_run0 : Option (Grid 12) := box11987_15_gram29_run0Rows.map Grid.ofRows
private theorem box11987_15_gram29_run0_eq : (box11987_15_gram28_left.bind (run row11987Orientation.signs 6 0xb3755310517454a0a0b7b075)) = box11987_15_gram29_run0 := by decide +kernel

private theorem box11987_15_gram29_run : box11987_15_gram28_left.bind (run row11987Orientation.signs 6 0xb3755310517454a0a0b7b075) = box11987_15_gram29_run0 :=
  box11987_15_gram29_run0_eq

private def box11987_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram29_run0 0 0 0 7 (107968508694237) false).map Grid.toRows)
private def box11987_15_gram29_left : Option (Grid 12) := box11987_15_gram29_leftRows.map Grid.ofRows
private theorem box11987_15_gram29_left_eq : splitChild? row11987Orientation.signs box11987_15_gram29_run0 0 0 0 7 (107968508694237) false = box11987_15_gram29_left := by decide +kernel

private def box11987_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram29_run0 0 0 0 7 (107968508694237) true).map Grid.toRows)
private def box11987_15_gram29_right : Option (Grid 12) := box11987_15_gram29_rightRows.map Grid.ofRows
private theorem box11987_15_gram29_right_eq : splitChild? row11987Orientation.signs box11987_15_gram29_run0 0 0 0 7 (107968508694237) true = box11987_15_gram29_right := by decide +kernel

private def box11987_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram29_left.bind (run row11987Orientation.signs 8 0x8254427154a084704071b17021707130))).map Grid.toRows)
private def box11987_15_gram30_run0 : Option (Grid 12) := box11987_15_gram30_run0Rows.map Grid.ofRows
private theorem box11987_15_gram30_run0_eq : (box11987_15_gram29_left.bind (run row11987Orientation.signs 8 0x8254427154a084704071b17021707130)) = box11987_15_gram30_run0 := by decide +kernel

private theorem box11987_15_gram30_run : box11987_15_gram29_left.bind (run row11987Orientation.signs 8 0x8254427154a084704071b17021707130) = box11987_15_gram30_run0 :=
  box11987_15_gram30_run0_eq

private def box11987_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram30_run0 0 0 0 5 (82433318673010) false).map Grid.toRows)
private def box11987_15_gram30_left : Option (Grid 12) := box11987_15_gram30_leftRows.map Grid.ofRows
private theorem box11987_15_gram30_left_eq : splitChild? row11987Orientation.signs box11987_15_gram30_run0 0 0 0 5 (82433318673010) false = box11987_15_gram30_left := by decide +kernel

private def box11987_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram30_run0 0 0 0 5 (82433318673010) true).map Grid.toRows)
private def box11987_15_gram30_right : Option (Grid 12) := box11987_15_gram30_rightRows.map Grid.ofRows
private theorem box11987_15_gram30_right_eq : splitChild? row11987Orientation.signs box11987_15_gram30_run0 0 0 0 5 (82433318673010) true = box11987_15_gram30_right := by decide +kernel

private def box11987_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram30_left.bind (run row11987Orientation.signs 32 0xb086b875869460748073875360b26472865276b165b14271b2514051b8508450745082504250b1502150612053108475b0755174b154b0548273807361726072547140717451b47054703270517021708750745072505120))).map Grid.toRows)
private def box11987_15_gram31_run0 : Option (Grid 12) := box11987_15_gram31_run0Rows.map Grid.ofRows
private theorem box11987_15_gram31_run0_eq : (box11987_15_gram30_left.bind (run row11987Orientation.signs 32 0xb086b875869460748073875360b26472865276b165b14271b2514051b8508450745082504250b1502150612053108475b0755174b154b0548273807361726072547140717451b47054703270517021708750745072505120)) = box11987_15_gram31_run0 := by decide +kernel

private def box11987_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram31_run0.bind (run row11987Orientation.signs 12 0xb086b875869460748073875360b26472865276b165b14271))).map Grid.toRows)
private def box11987_15_gram31_run32 : Option (Grid 12) := box11987_15_gram31_run32Rows.map Grid.ofRows
private theorem box11987_15_gram31_run32_eq : (box11987_15_gram31_run0.bind (run row11987Orientation.signs 12 0xb086b875869460748073875360b26472865276b165b14271)) = box11987_15_gram31_run32 := by decide +kernel

private theorem box11987_15_gram31_run : box11987_15_gram30_left.bind (run row11987Orientation.signs 44 0xb086b875869460748073875360b26472865276b165b14271b2514051b8508450745082504250b1502150612053108475b0755174b154b0548273807361726072547140717451b47054703270517021708750745072505120) = box11987_15_gram31_run32 :=
  run_from_eq row11987Orientation.signs 32 12 0xb086b875869460748073875360b26472865276b165b14271b2514051b8508450745082504250b1502150612053108475b0755174b154b0548273807361726072547140717451b47054703270517021708750745072505120 box11987_15_gram31_run0_eq (box11987_15_gram31_run32_eq)

def box11987_15_gram31 : Tree 12 := .close 44 0xb086b875869460748073875360b26472865276b165b14271b2514051b8508450745082504250b1502150612053108475b0755174b154b0548273807361726072547140717451b47054703270517021708750745072505120
private theorem box11987_15_gram31_checked : box11987_15_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram31_run (by decide +kernel)

private def box11987_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram30_right.bind (run row11987Orientation.signs 10 0x76b2b28554a084508250b085a0858073b8508750))).map Grid.toRows)
private def box11987_15_gram32_run0 : Option (Grid 12) := box11987_15_gram32_run0Rows.map Grid.ofRows
private theorem box11987_15_gram32_run0_eq : (box11987_15_gram30_right.bind (run row11987Orientation.signs 10 0x76b2b28554a084508250b085a0858073b8508750)) = box11987_15_gram32_run0 := by decide +kernel

private theorem box11987_15_gram32_run : box11987_15_gram30_right.bind (run row11987Orientation.signs 10 0x76b2b28554a084508250b085a0858073b8508750) = box11987_15_gram32_run0 :=
  box11987_15_gram32_run0_eq

private def box11987_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram32_run0 0 0 0 7 (102667464042998) false).map Grid.toRows)
private def box11987_15_gram32_left : Option (Grid 12) := box11987_15_gram32_leftRows.map Grid.ofRows
private theorem box11987_15_gram32_left_eq : splitChild? row11987Orientation.signs box11987_15_gram32_run0 0 0 0 7 (102667464042998) false = box11987_15_gram32_left := by decide +kernel

private def box11987_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram32_run0 0 0 0 7 (102667464042998) true).map Grid.toRows)
private def box11987_15_gram32_right : Option (Grid 12) := box11987_15_gram32_rightRows.map Grid.ofRows
private theorem box11987_15_gram32_right_eq : splitChild? row11987Orientation.signs box11987_15_gram32_run0 0 0 0 7 (102667464042998) true = box11987_15_gram32_right := by decide +kernel

private def box11987_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram32_left.bind (run row11987Orientation.signs 32 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b14071b45154704370b1705170845074504250642061204310b07590a493845174b15461726072513242714071b470847054705370437032702170745072507130))).map Grid.toRows)
private def box11987_15_gram33_run0 : Option (Grid 12) := box11987_15_gram33_run0Rows.map Grid.ofRows
private theorem box11987_15_gram33_run0_eq : (box11987_15_gram32_left.bind (run row11987Orientation.signs 32 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b14071b45154704370b1705170845074504250642061204310b07590a493845174b15461726072513242714071b470847054705370437032702170745072507130)) = box11987_15_gram33_run0 := by decide +kernel

private def box11987_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram33_run0.bind (run row11987Orientation.signs 23 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b1))).map Grid.toRows)
private def box11987_15_gram33_run32 : Option (Grid 12) := box11987_15_gram33_run32Rows.map Grid.ofRows
private theorem box11987_15_gram33_run32_eq : (box11987_15_gram33_run0.bind (run row11987Orientation.signs 23 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b1)) = box11987_15_gram33_run32 := by decide +kernel

private theorem box11987_15_gram33_run : box11987_15_gram32_left.bind (run row11987Orientation.signs 55 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b14071b45154704370b1705170845074504250642061204310b07590a493845174b15461726072513242714071b470847054705370437032702170745072507130) = box11987_15_gram33_run32 :=
  run_from_eq row11987Orientation.signs 32 23 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b14071b45154704370b1705170845074504250642061204310b07590a493845174b15461726072513242714071b470847054705370437032702170745072507130 box11987_15_gram33_run0_eq (box11987_15_gram33_run32_eq)

def box11987_15_gram33 : Tree 12 := .close 55 0x9086869490846074647290628652605276b165b160714071745184a0a0b761745174b154b05492436472617276b14071b45154704370b1705170845074504250642061204310b07590a493845174b15461726072513242714071b470847054705370437032702170745072507130
private theorem box11987_15_gram33_checked : box11987_15_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram33_run (by decide +kernel)

private def box11987_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram32_right.bind (run row11987Orientation.signs 31 0x504240717421429892b6b9859243427195803270b2859384908484a054a084508250431095a8a0b7b875a875b07590a48073407143702170875072307130))).map Grid.toRows)
private def box11987_15_gram34_run0 : Option (Grid 12) := box11987_15_gram34_run0Rows.map Grid.ofRows
private theorem box11987_15_gram34_run0_eq : (box11987_15_gram32_right.bind (run row11987Orientation.signs 31 0x504240717421429892b6b9859243427195803270b2859384908484a054a084508250431095a8a0b7b875a875b07590a48073407143702170875072307130)) = box11987_15_gram34_run0 := by decide +kernel

private theorem box11987_15_gram34_run : box11987_15_gram32_right.bind (run row11987Orientation.signs 31 0x504240717421429892b6b9859243427195803270b2859384908484a054a084508250431095a8a0b7b875a875b07590a48073407143702170875072307130) = box11987_15_gram34_run0 :=
  box11987_15_gram34_run0_eq

def box11987_15_gram34 : Tree 12 := .close 31 0x504240717421429892b6b9859243427195803270b2859384908484a054a084508250431095a8a0b7b875a875b07590a48073407143702170875072307130
private theorem box11987_15_gram34_checked : box11987_15_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram34_run (by decide +kernel)

def box11987_15_gram32 : Tree 12 := .split 10 0x76b2b28554a084508250b085a0858073b8508750 0 7 (102667464042998) box11987_15_gram33 box11987_15_gram34
private theorem box11987_15_gram32_checked : box11987_15_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram32_run box11987_15_gram32_left_eq box11987_15_gram32_right_eq box11987_15_gram33_checked box11987_15_gram34_checked

def box11987_15_gram30 : Tree 12 := .split 8 0x8254427154a084704071b17021707130 0 5 (82433318673010) box11987_15_gram31 box11987_15_gram32
private theorem box11987_15_gram30_checked : box11987_15_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram30_run box11987_15_gram30_left_eq box11987_15_gram30_right_eq box11987_15_gram31_checked box11987_15_gram32_checked

private def box11987_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram29_right.bind (run row11987Orientation.signs 31 0x21306120321076b2427121303210b276213032102130321021303210b285825021304310b875a2758273b173807361726072407132702170875072307130))).map Grid.toRows)
private def box11987_15_gram35_run0 : Option (Grid 12) := box11987_15_gram35_run0Rows.map Grid.ofRows
private theorem box11987_15_gram35_run0_eq : (box11987_15_gram29_right.bind (run row11987Orientation.signs 31 0x21306120321076b2427121303210b276213032102130321021303210b285825021304310b875a2758273b173807361726072407132702170875072307130)) = box11987_15_gram35_run0 := by decide +kernel

private theorem box11987_15_gram35_run : box11987_15_gram29_right.bind (run row11987Orientation.signs 31 0x21306120321076b2427121303210b276213032102130321021303210b285825021304310b875a2758273b173807361726072407132702170875072307130) = box11987_15_gram35_run0 :=
  box11987_15_gram35_run0_eq

private def box11987_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram35_run0 0 0 0 5 (82433318673010) false).map Grid.toRows)
private def box11987_15_gram35_left : Option (Grid 12) := box11987_15_gram35_leftRows.map Grid.ofRows
private theorem box11987_15_gram35_left_eq : splitChild? row11987Orientation.signs box11987_15_gram35_run0 0 0 0 5 (82433318673010) false = box11987_15_gram35_left := by decide +kernel

private def box11987_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram35_run0 0 0 0 5 (82433318673010) true).map Grid.toRows)
private def box11987_15_gram35_right : Option (Grid 12) := box11987_15_gram35_rightRows.map Grid.ofRows
private theorem box11987_15_gram35_right_eq : splitChild? row11987Orientation.signs box11987_15_gram35_run0 0 0 0 5 (82433318673010) true = box11987_15_gram35_right := by decide +kernel

private def box11987_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram35_left.bind (run row11987Orientation.signs 19 0xb276b15476b1b451b154b451b1755174b154b45154a0a2506420a0b7b175b075825042505120))).map Grid.toRows)
private def box11987_15_gram36_run0 : Option (Grid 12) := box11987_15_gram36_run0Rows.map Grid.ofRows
private theorem box11987_15_gram36_run0_eq : (box11987_15_gram35_left.bind (run row11987Orientation.signs 19 0xb276b15476b1b451b154b451b1755174b154b45154a0a2506420a0b7b175b075825042505120)) = box11987_15_gram36_run0 := by decide +kernel

private theorem box11987_15_gram36_run : box11987_15_gram35_left.bind (run row11987Orientation.signs 19 0xb276b15476b1b451b154b451b1755174b154b45154a0a2506420a0b7b175b075825042505120) = box11987_15_gram36_run0 :=
  box11987_15_gram36_run0_eq

private def box11987_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram36_run0 0 0 0 7 (113269553345476) false).map Grid.toRows)
private def box11987_15_gram36_left : Option (Grid 12) := box11987_15_gram36_leftRows.map Grid.ofRows
private theorem box11987_15_gram36_left_eq : splitChild? row11987Orientation.signs box11987_15_gram36_run0 0 0 0 7 (113269553345476) false = box11987_15_gram36_left := by decide +kernel

private def box11987_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_15_gram36_run0 0 0 0 7 (113269553345476) true).map Grid.toRows)
private def box11987_15_gram36_right : Option (Grid 12) := box11987_15_gram36_rightRows.map Grid.ofRows
private theorem box11987_15_gram36_right_eq : splitChild? row11987Orientation.signs box11987_15_gram36_run0 0 0 0 7 (113269553345476) true = box11987_15_gram36_right := by decide +kernel

private def box11987_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram36_left.bind (run row11987Orientation.signs 32 0x746276b161b8649886946174b15464726172865276b165b1b451745184a054a0b1708450425081506120a0b7b07561745174b154617276b1547142714071b4517451517021707130))).map Grid.toRows)
private def box11987_15_gram37_run0 : Option (Grid 12) := box11987_15_gram37_run0Rows.map Grid.ofRows
private theorem box11987_15_gram37_run0_eq : (box11987_15_gram36_left.bind (run row11987Orientation.signs 32 0x746276b161b8649886946174b15464726172865276b165b1b451745184a054a0b1708450425081506120a0b7b07561745174b154617276b1547142714071b4517451517021707130)) = box11987_15_gram37_run0 := by decide +kernel

private def box11987_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram37_run0.bind (run row11987Orientation.signs 4 0x746276b161b86498))).map Grid.toRows)
private def box11987_15_gram37_run32 : Option (Grid 12) := box11987_15_gram37_run32Rows.map Grid.ofRows
private theorem box11987_15_gram37_run32_eq : (box11987_15_gram37_run0.bind (run row11987Orientation.signs 4 0x746276b161b86498)) = box11987_15_gram37_run32 := by decide +kernel

private theorem box11987_15_gram37_run : box11987_15_gram36_left.bind (run row11987Orientation.signs 36 0x746276b161b8649886946174b15464726172865276b165b1b451745184a054a0b1708450425081506120a0b7b07561745174b154617276b1547142714071b4517451517021707130) = box11987_15_gram37_run32 :=
  run_from_eq row11987Orientation.signs 32 4 0x746276b161b8649886946174b15464726172865276b165b1b451745184a054a0b1708450425081506120a0b7b07561745174b154617276b1547142714071b4517451517021707130 box11987_15_gram37_run0_eq (box11987_15_gram37_run32_eq)

def box11987_15_gram37 : Tree 12 := .close 36 0x746276b161b8649886946174b15464726172865276b165b1b451745184a054a0b1708450425081506120a0b7b07561745174b154617276b1547142714071b4517451517021707130
private theorem box11987_15_gram37_checked : box11987_15_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box11987_15_gram37_run (by decide +kernel)

private def box11987_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram36_right.bind (run row11987Orientation.signs 32 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450a2508250425074302130531043103210a0b7b276b875a875a275b075617480736472a3726372b1726172b07276b1427140314370327051702170875072307130))).map Grid.toRows)
private def box11987_15_gram38_run0 : Option (Grid 12) := box11987_15_gram38_run0Rows.map Grid.ofRows
private theorem box11987_15_gram38_run0_eq : (box11987_15_gram36_right.bind (run row11987Orientation.signs 32 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450a2508250425074302130531043103210a0b7b276b875a875a275b075617480736472a3726372b1726172b07276b1427140314370327051702170875072307130)) = box11987_15_gram38_run0 := by decide +kernel

private def box11987_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram38_run0.bind (run row11987Orientation.signs 32 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450))).map Grid.toRows)
private def box11987_15_gram38_run32 : Option (Grid 12) := box11987_15_gram38_run32Rows.map Grid.ofRows
private theorem box11987_15_gram38_run32_eq : (box11987_15_gram38_run0.bind (run row11987Orientation.signs 32 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450)) = box11987_15_gram38_run32 := by decide +kernel

private def box11987_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram38_run32.bind (run row11987Orientation.signs 14 0xb685b865869486a365a36472a3726372b862763276b1427186a084a0))).map Grid.toRows)
private def box11987_15_gram38_run64 : Option (Grid 12) := box11987_15_gram38_run64Rows.map Grid.ofRows
private theorem box11987_15_gram38_run64_eq : (box11987_15_gram38_run32.bind (run row11987Orientation.signs 14 0xb685b865869486a365a36472a3726372b862763276b1427186a084a0)) = box11987_15_gram38_run64 := by decide +kernel

private theorem box11987_15_gram38_run : box11987_15_gram36_right.bind (run row11987Orientation.signs 78 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450a2508250425074302130531043103210a0b7b276b875a875a275b075617480736472a3726372b1726172b07276b1427140314370327051702170875072307130) = box11987_15_gram38_run64 :=
  run_from_eq row11987Orientation.signs 32 46 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450a2508250425074302130531043103210a0b7b276b875a875a275b075617480736472a3726372b1726172b07276b1427140314370327051702170875072307130 box11987_15_gram38_run0_eq (run_from_eq row11987Orientation.signs 32 14 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450 box11987_15_gram38_run32_eq (box11987_15_gram38_run64_eq))

def box11987_15_gram38 : Tree 12 := .close 78 0xb685b865869486a365a36472a3726372b862763276b1427186a084a065808450a250743021306520532043103210a6b863a8a6b7b276b2858694617486a36472a3726372b1726172a0726072a63276b14271403184a04370b1708450a2508250425074302130531043103210a0b7b276b875a875a275b075617480736472a3726372b1726172b07276b1427140314370327051702170875072307130
private theorem box11987_15_gram38_checked : box11987_15_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram38_run (by decide +kernel)

def box11987_15_gram36 : Tree 12 := .split 19 0xb276b15476b1b451b154b451b1755174b154b45154a0a2506420a0b7b175b075825042505120 0 7 (113269553345476) box11987_15_gram37 box11987_15_gram38
private theorem box11987_15_gram36_checked : box11987_15_gram36.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram36_run box11987_15_gram36_left_eq box11987_15_gram36_right_eq box11987_15_gram37_checked box11987_15_gram38_checked

private def box11987_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram35_right.bind (run row11987Orientation.signs 32 0xb865869486a365a36472637276b165206320a6b860b86498a6b78694617464726172607286b176b161746472a372617276b184a0b17081708450a285b085a085b875a875b075a0758073537087504250))).map Grid.toRows)
private def box11987_15_gram39_run0 : Option (Grid 12) := box11987_15_gram39_run0Rows.map Grid.ofRows
private theorem box11987_15_gram39_run0_eq : (box11987_15_gram35_right.bind (run row11987Orientation.signs 32 0xb865869486a365a36472637276b165206320a6b860b86498a6b78694617464726172607286b176b161746472a372617276b184a0b17081708450a285b085a085b875a875b075a0758073537087504250)) = box11987_15_gram39_run0 := by decide +kernel

private def box11987_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram39_run0.bind (run row11987Orientation.signs 8 0xb865869486a365a36472637276b16520))).map Grid.toRows)
private def box11987_15_gram39_run32 : Option (Grid 12) := box11987_15_gram39_run32Rows.map Grid.ofRows
private theorem box11987_15_gram39_run32_eq : (box11987_15_gram39_run0.bind (run row11987Orientation.signs 8 0xb865869486a365a36472637276b16520)) = box11987_15_gram39_run32 := by decide +kernel

private theorem box11987_15_gram39_run : box11987_15_gram35_right.bind (run row11987Orientation.signs 40 0xb865869486a365a36472637276b165206320a6b860b86498a6b78694617464726172607286b176b161746472a372617276b184a0b17081708450a285b085a085b875a875b075a0758073537087504250) = box11987_15_gram39_run32 :=
  run_from_eq row11987Orientation.signs 32 8 0xb865869486a365a36472637276b165206320a6b860b86498a6b78694617464726172607286b176b161746472a372617276b184a0b17081708450a285b085a085b875a875b075a0758073537087504250 box11987_15_gram39_run0_eq (box11987_15_gram39_run32_eq)

def box11987_15_gram39 : Tree 12 := .close 40 0xb865869486a365a36472637276b165206320a6b860b86498a6b78694617464726172607286b176b161746472a372617276b184a0b17081708450a285b085a085b875a875b075a0758073537087504250
private theorem box11987_15_gram39_checked : box11987_15_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram39_run (by decide +kernel)

def box11987_15_gram35 : Tree 12 := .split 31 0x21306120321076b2427121303210b276213032102130321021303210b285825021304310b875a2758273b173807361726072407132702170875072307130 0 5 (82433318673010) box11987_15_gram36 box11987_15_gram39
private theorem box11987_15_gram35_checked : box11987_15_gram35.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram35_run box11987_15_gram35_left_eq box11987_15_gram35_right_eq box11987_15_gram36_checked box11987_15_gram39_checked

def box11987_15_gram29 : Tree 12 := .split 6 0xb3755310517454a0a0b7b075 0 7 (107968508694237) box11987_15_gram30 box11987_15_gram35
private theorem box11987_15_gram29_checked : box11987_15_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram29_run box11987_15_gram29_left_eq box11987_15_gram29_right_eq box11987_15_gram30_checked box11987_15_gram35_checked

private def box11987_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_15_gram28_right.bind (run row11987Orientation.signs 23 0x40929052429892b6b9859285958090844250b28590a484a054a0825095a8a0b7a085b875a875b075827380738750))).map Grid.toRows)
private def box11987_15_gram40_run0 : Option (Grid 12) := box11987_15_gram40_run0Rows.map Grid.ofRows
private theorem box11987_15_gram40_run0_eq : (box11987_15_gram28_right.bind (run row11987Orientation.signs 23 0x40929052429892b6b9859285958090844250b28590a484a054a0825095a8a0b7a085b875a875b075827380738750)) = box11987_15_gram40_run0 := by decide +kernel

private theorem box11987_15_gram40_run : box11987_15_gram28_right.bind (run row11987Orientation.signs 23 0x40929052429892b6b9859285958090844250b28590a484a054a0825095a8a0b7a085b875a875b075827380738750) = box11987_15_gram40_run0 :=
  box11987_15_gram40_run0_eq

def box11987_15_gram40 : Tree 12 := .close 23 0x40929052429892b6b9859285958090844250b28590a484a054a0825095a8a0b7a085b875a875b075827380738750
private theorem box11987_15_gram40_checked : box11987_15_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box11987_15_gram40_run (by decide +kernel)

def box11987_15_gram28 : Tree 12 := .split 6 0x427140713270517072307130 0 5 (92944708016892) box11987_15_gram29 box11987_15_gram40
private theorem box11987_15_gram28_checked : box11987_15_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram28_run box11987_15_gram28_left_eq box11987_15_gram28_right_eq box11987_15_gram29_checked box11987_15_gram40_checked

def box11987_15_gram18 : Tree 12 := .split 4 0xb085a085b0758750 0 7 (97366419391759) box11987_15_gram19 box11987_15_gram28
theorem box11987_15_gram18_checked : box11987_15_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram18_run box11987_15_gram18_left_eq box11987_15_gram18_right_eq box11987_15_gram19_checked box11987_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
