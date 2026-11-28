module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram619_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217321303210217321303210213032102173))).map Grid.toRows)
private def box27686_14_gram629_run0 : Option (Grid 12) := box27686_14_gram629_run0Rows.map Grid.ofRows
private theorem box27686_14_gram629_run0_eq : (box27686_14_gram619_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217321303210217321303210213032102173)) = box27686_14_gram629_run0 := by decide +kernel

private theorem box27686_14_gram629_run : box27686_14_gram619_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217321303210217321303210213032102173) = box27686_14_gram629_run0 :=
  box27686_14_gram629_run0_eq

private def box27686_14_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram629_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram629_left : Option (Grid 12) := box27686_14_gram629_leftRows.map Grid.ofRows
private theorem box27686_14_gram629_left_eq : splitChild? row27686Orientation.signs box27686_14_gram629_run0 0 0 1 10 (90676120585678) false = box27686_14_gram629_left := by decide +kernel

private def box27686_14_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram629_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram629_right : Option (Grid 12) := box27686_14_gram629_rightRows.map Grid.ofRows
private theorem box27686_14_gram629_right_eq : splitChild? row27686Orientation.signs box27686_14_gram629_run0 0 0 1 10 (90676120585678) true = box27686_14_gram629_right := by decide +kernel

private def box27686_14_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram629_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_14_gram630_run0 : Option (Grid 12) := box27686_14_gram630_run0Rows.map Grid.ofRows
private theorem box27686_14_gram630_run0_eq : (box27686_14_gram629_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_14_gram630_run0 := by decide +kernel

private theorem box27686_14_gram630_run : box27686_14_gram629_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_14_gram630_run0 :=
  box27686_14_gram630_run0_eq

private def box27686_14_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram630_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram630_left : Option (Grid 12) := box27686_14_gram630_leftRows.map Grid.ofRows
private theorem box27686_14_gram630_left_eq : splitChild? row27686Orientation.signs box27686_14_gram630_run0 0 0 3 7 (51003243083561) false = box27686_14_gram630_left := by decide +kernel

private def box27686_14_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram630_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram630_right : Option (Grid 12) := box27686_14_gram630_rightRows.map Grid.ofRows
private theorem box27686_14_gram630_right_eq : splitChild? row27686Orientation.signs box27686_14_gram630_run0 0 0 3 7 (51003243083561) true = box27686_14_gram630_right := by decide +kernel

private def box27686_14_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram630_left.bind (run row27686Orientation.signs 32 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685857385a1a621862161a582738173765387a1a6212130321061a58573a2738173a653635287a12130321052738173217387a121303210817321736372a3715371))).map Grid.toRows)
private def box27686_14_gram631_run0 : Option (Grid 12) := box27686_14_gram631_run0Rows.map Grid.ofRows
private theorem box27686_14_gram631_run0_eq : (box27686_14_gram630_left.bind (run row27686Orientation.signs 32 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685857385a1a621862161a582738173765387a1a6212130321061a58573a2738173a653635287a12130321052738173217387a121303210817321736372a3715371)) = box27686_14_gram631_run0 := by decide +kernel

private def box27686_14_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram631_run0.bind (run row27686Orientation.signs 19 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685))).map Grid.toRows)
private def box27686_14_gram631_run32 : Option (Grid 12) := box27686_14_gram631_run32Rows.map Grid.ofRows
private theorem box27686_14_gram631_run32_eq : (box27686_14_gram631_run0.bind (run row27686Orientation.signs 19 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685)) = box27686_14_gram631_run32 := by decide +kernel

private theorem box27686_14_gram631_run : box27686_14_gram630_left.bind (run row27686Orientation.signs 51 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685857385a1a621862161a582738173765387a1a6212130321061a58573a2738173a653635287a12130321052738173217387a121303210817321736372a3715371) = box27686_14_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685857385a1a621862161a582738173765387a1a6212130321061a58573a2738173a653635287a12130321052738173217387a121303210817321736372a3715371 box27686_14_gram631_run0_eq (box27686_14_gram631_run32_eq)

def box27686_14_gram631 : Tree 12 := .close 51 0x31202186617582658673857382736173756352637632632163876175763287a1321063a8a685857385a1a621862161a582738173765387a1a6212130321061a58573a2738173a653635287a12130321052738173217387a121303210817321736372a3715371
private theorem box27686_14_gram631_checked : box27686_14_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram631_run (by decide +kernel)

private def box27686_14_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram630_right.bind (run row27686Orientation.signs 11 0x98303210817380736372703287a12130321081732173))).map Grid.toRows)
private def box27686_14_gram632_run0 : Option (Grid 12) := box27686_14_gram632_run0Rows.map Grid.ofRows
private theorem box27686_14_gram632_run0_eq : (box27686_14_gram630_right.bind (run row27686Orientation.signs 11 0x98303210817380736372703287a12130321081732173)) = box27686_14_gram632_run0 := by decide +kernel

private theorem box27686_14_gram632_run : box27686_14_gram630_right.bind (run row27686Orientation.signs 11 0x98303210817380736372703287a12130321081732173) = box27686_14_gram632_run0 :=
  box27686_14_gram632_run0_eq

private def box27686_14_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram632_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram632_left : Option (Grid 12) := box27686_14_gram632_leftRows.map Grid.ofRows
private theorem box27686_14_gram632_left_eq : splitChild? row27686Orientation.signs box27686_14_gram632_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram632_left := by decide +kernel

private def box27686_14_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram632_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram632_right : Option (Grid 12) := box27686_14_gram632_rightRows.map Grid.ofRows
private theorem box27686_14_gram632_right_eq : splitChild? row27686Orientation.signs box27686_14_gram632_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram632_right := by decide +kernel

private def box27686_14_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram632_left.bind (run row27686Orientation.signs 32 0x81766175763287a186b963b996b8b39896a5a974819395739173a653765363529871957197318621918061a595749174a9839783827352738073a653635287a1987153719731917497835273817387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_14_gram633_run0 : Option (Grid 12) := box27686_14_gram633_run0Rows.map Grid.ofRows
private theorem box27686_14_gram633_run0_eq : (box27686_14_gram632_left.bind (run row27686Orientation.signs 32 0x81766175763287a186b963b996b8b39896a5a974819395739173a653765363529871957197318621918061a595749174a9839783827352738073a653635287a1987153719731917497835273817387a175a1a471a37153717031)) = box27686_14_gram633_run0 := by decide +kernel

private def box27686_14_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram633_run0.bind (run row27686Orientation.signs 13 0x81766175763287a186b963b996b8b39896a5a974819395739173))).map Grid.toRows)
private def box27686_14_gram633_run32 : Option (Grid 12) := box27686_14_gram633_run32Rows.map Grid.ofRows
private theorem box27686_14_gram633_run32_eq : (box27686_14_gram633_run0.bind (run row27686Orientation.signs 13 0x81766175763287a186b963b996b8b39896a5a974819395739173)) = box27686_14_gram633_run32 := by decide +kernel

private theorem box27686_14_gram633_run : box27686_14_gram632_left.bind (run row27686Orientation.signs 45 0x81766175763287a186b963b996b8b39896a5a974819395739173a653765363529871957197318621918061a595749174a9839783827352738073a653635287a1987153719731917497835273817387a175a1a471a37153717031) = box27686_14_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81766175763287a186b963b996b8b39896a5a974819395739173a653765363529871957197318621918061a595749174a9839783827352738073a653635287a1987153719731917497835273817387a175a1a471a37153717031 box27686_14_gram633_run0_eq (box27686_14_gram633_run32_eq)

def box27686_14_gram633 : Tree 12 := .close 45 0x81766175763287a186b963b996b8b39896a5a974819395739173a653765363529871957197318621918061a595749174a9839783827352738073a653635287a1987153719731917497835273817387a175a1a471a37153717031
private theorem box27686_14_gram633_checked : box27686_14_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram633_run (by decide +kernel)

private def box27686_14_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram632_right.bind (run row27686Orientation.signs 30 0x8053856286718571826186217621618761758273527387a176212130321061a58173a6537653635287a153712130321052738173217375a1a3715371))).map Grid.toRows)
private def box27686_14_gram634_run0 : Option (Grid 12) := box27686_14_gram634_run0Rows.map Grid.ofRows
private theorem box27686_14_gram634_run0_eq : (box27686_14_gram632_right.bind (run row27686Orientation.signs 30 0x8053856286718571826186217621618761758273527387a176212130321061a58173a6537653635287a153712130321052738173217375a1a3715371)) = box27686_14_gram634_run0 := by decide +kernel

private theorem box27686_14_gram634_run : box27686_14_gram632_right.bind (run row27686Orientation.signs 30 0x8053856286718571826186217621618761758273527387a176212130321061a58173a6537653635287a153712130321052738173217375a1a3715371) = box27686_14_gram634_run0 :=
  box27686_14_gram634_run0_eq

def box27686_14_gram634 : Tree 12 := .close 30 0x8053856286718571826186217621618761758273527387a176212130321061a58173a6537653635287a153712130321052738173217375a1a3715371
private theorem box27686_14_gram634_checked : box27686_14_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram632_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram634_run (by decide +kernel)

def box27686_14_gram632 : Tree 12 := .split 11 0x98303210817380736372703287a12130321081732173 1 7 (-32734854658264) box27686_14_gram633 box27686_14_gram634
private theorem box27686_14_gram632_checked : box27686_14_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram630_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram632_run box27686_14_gram632_left_eq box27686_14_gram632_right_eq box27686_14_gram633_checked box27686_14_gram634_checked

def box27686_14_gram630 : Tree 12 := .split 2 0x87a175a1 3 7 (51003243083561) box27686_14_gram631 box27686_14_gram632
private theorem box27686_14_gram630_checked : box27686_14_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram630_run box27686_14_gram630_left_eq box27686_14_gram630_right_eq box27686_14_gram631_checked box27686_14_gram632_checked

private def box27686_14_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram629_right.bind (run row27686Orientation.signs 6 0x537187a3637275a1a471a371))).map Grid.toRows)
private def box27686_14_gram635_run0 : Option (Grid 12) := box27686_14_gram635_run0Rows.map Grid.ofRows
private theorem box27686_14_gram635_run0_eq : (box27686_14_gram629_right.bind (run row27686Orientation.signs 6 0x537187a3637275a1a471a371)) = box27686_14_gram635_run0 := by decide +kernel

private theorem box27686_14_gram635_run : box27686_14_gram629_right.bind (run row27686Orientation.signs 6 0x537187a3637275a1a471a371) = box27686_14_gram635_run0 :=
  box27686_14_gram635_run0_eq

private def box27686_14_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram635_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram635_left : Option (Grid 12) := box27686_14_gram635_leftRows.map Grid.ofRows
private theorem box27686_14_gram635_left_eq : splitChild? row27686Orientation.signs box27686_14_gram635_run0 0 0 3 7 (51003243083561) false = box27686_14_gram635_left := by decide +kernel

private def box27686_14_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram635_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram635_right : Option (Grid 12) := box27686_14_gram635_rightRows.map Grid.ofRows
private theorem box27686_14_gram635_right_eq : splitChild? row27686Orientation.signs box27686_14_gram635_run0 0 0 3 7 (51003243083561) true = box27686_14_gram635_right := by decide +kernel

private def box27686_14_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram635_left.bind (run row27686Orientation.signs 32 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a58573a273817387a1a62186212130321061a5a2738273817387a1a6212130321081732173615287a140312130321043a7a27352738173217387a1a37153717031))).map Grid.toRows)
private def box27686_14_gram636_run0 : Option (Grid 12) := box27686_14_gram636_run0Rows.map Grid.ofRows
private theorem box27686_14_gram636_run0_eq : (box27686_14_gram635_left.bind (run row27686Orientation.signs 32 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a58573a273817387a1a62186212130321061a5a2738273817387a1a6212130321081732173615287a140312130321043a7a27352738173217387a1a37153717031)) = box27686_14_gram636_run0 := by decide +kernel

private def box27686_14_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram636_run0.bind (run row27686Orientation.signs 22 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a5))).map Grid.toRows)
private def box27686_14_gram636_run32 : Option (Grid 12) := box27686_14_gram636_run32Rows.map Grid.ofRows
private theorem box27686_14_gram636_run32_eq : (box27686_14_gram636_run0.bind (run row27686Orientation.signs 22 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a5)) = box27686_14_gram636_run32 := by decide +kernel

private theorem box27686_14_gram636_run : box27686_14_gram635_left.bind (run row27686Orientation.signs 54 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a58573a273817387a1a62186212130321061a5a2738273817387a1a6212130321081732173615287a140312130321043a7a27352738173217387a1a37153717031) = box27686_14_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a58573a273817387a1a62186212130321061a5a2738273817387a1a6212130321081732173615287a140312130321043a7a27352738173217387a1a37153717031 box27686_14_gram636_run0_eq (box27686_14_gram636_run32_eq)

private def box27686_14_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram636_run32 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram636_left : Option (Grid 12) := box27686_14_gram636_leftRows.map Grid.ofRows
private theorem box27686_14_gram636_left_eq : splitChild? row27686Orientation.signs box27686_14_gram636_run32 0 0 1 7 (-32734854658264) false = box27686_14_gram636_left := by decide +kernel

private def box27686_14_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram636_run32 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram636_right : Option (Grid 12) := box27686_14_gram636_rightRows.map Grid.ofRows
private theorem box27686_14_gram636_right_eq : splitChild? row27686Orientation.signs box27686_14_gram636_run32 0 0 1 7 (-32734854658264) true = box27686_14_gram636_right := by decide +kernel

private def box27686_14_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram636_left.bind (run row27686Orientation.signs 32 0x8471846184906490964096b898b66175817360728732763287a184a1768182614031862163219840964096b863a884a743a764a5a68561758573827381738073873287a175a18571a471847164715471a371537143718261703176219840))).map Grid.toRows)
private def box27686_14_gram637_run0 : Option (Grid 12) := box27686_14_gram637_run0Rows.map Grid.ofRows
private theorem box27686_14_gram637_run0_eq : (box27686_14_gram636_left.bind (run row27686Orientation.signs 32 0x8471846184906490964096b898b66175817360728732763287a184a1768182614031862163219840964096b863a884a743a764a5a68561758573827381738073873287a175a18571a471847164715471a371537143718261703176219840)) = box27686_14_gram637_run0 := by decide +kernel

private def box27686_14_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram637_run0.bind (run row27686Orientation.signs 15 0x8471846184906490964096b898b66175817360728732763287a184a17681))).map Grid.toRows)
private def box27686_14_gram637_run32 : Option (Grid 12) := box27686_14_gram637_run32Rows.map Grid.ofRows
private theorem box27686_14_gram637_run32_eq : (box27686_14_gram637_run0.bind (run row27686Orientation.signs 15 0x8471846184906490964096b898b66175817360728732763287a184a17681)) = box27686_14_gram637_run32 := by decide +kernel

private theorem box27686_14_gram637_run : box27686_14_gram636_left.bind (run row27686Orientation.signs 47 0x8471846184906490964096b898b66175817360728732763287a184a1768182614031862163219840964096b863a884a743a764a5a68561758573827381738073873287a175a18571a471847164715471a371537143718261703176219840) = box27686_14_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8471846184906490964096b898b66175817360728732763287a184a1768182614031862163219840964096b863a884a743a764a5a68561758573827381738073873287a175a18571a471847164715471a371537143718261703176219840 box27686_14_gram637_run0_eq (box27686_14_gram637_run32_eq)

def box27686_14_gram637 : Tree 12 := .close 47 0x8471846184906490964096b898b66175817360728732763287a184a1768182614031862163219840964096b863a884a743a764a5a68561758573827381738073873287a175a18571a471847164715471a371537143718261703176219840
private theorem box27686_14_gram637_checked : box27686_14_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram637_run (by decide +kernel)

private def box27686_14_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram636_right.bind (run row27686Orientation.signs 32 0x52b6b2865286857675a3b28385738273a382b3528732763287a17681b281867163715371826176212130321063a8b586a6856175b165b183857352738173217387a175a1a6718671a37153717621))).map Grid.toRows)
private def box27686_14_gram638_run0 : Option (Grid 12) := box27686_14_gram638_run0Rows.map Grid.ofRows
private theorem box27686_14_gram638_run0_eq : (box27686_14_gram636_right.bind (run row27686Orientation.signs 32 0x52b6b2865286857675a3b28385738273a382b3528732763287a17681b281867163715371826176212130321063a8b586a6856175b165b183857352738173217387a175a1a6718671a37153717621)) = box27686_14_gram638_run0 := by decide +kernel

private def box27686_14_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram638_run0.bind (run row27686Orientation.signs 7 0x52b6b2865286857675a3b2838573))).map Grid.toRows)
private def box27686_14_gram638_run32 : Option (Grid 12) := box27686_14_gram638_run32Rows.map Grid.ofRows
private theorem box27686_14_gram638_run32_eq : (box27686_14_gram638_run0.bind (run row27686Orientation.signs 7 0x52b6b2865286857675a3b2838573)) = box27686_14_gram638_run32 := by decide +kernel

private theorem box27686_14_gram638_run : box27686_14_gram636_right.bind (run row27686Orientation.signs 39 0x52b6b2865286857675a3b28385738273a382b3528732763287a17681b281867163715371826176212130321063a8b586a6856175b165b183857352738173217387a175a1a6718671a37153717621) = box27686_14_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b2865286857675a3b28385738273a382b3528732763287a17681b281867163715371826176212130321063a8b586a6856175b165b183857352738173217387a175a1a6718671a37153717621 box27686_14_gram638_run0_eq (box27686_14_gram638_run32_eq)

def box27686_14_gram638 : Tree 12 := .close 39 0x52b6b2865286857675a3b28385738273a382b3528732763287a17681b281867163715371826176212130321063a8b586a6856175b165b183857352738173217387a175a1a6718671a37153717621
private theorem box27686_14_gram638_checked : box27686_14_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram638_run (by decide +kernel)

def box27686_14_gram636 : Tree 12 := .split 54 0x84a7b58681738073873287a182618621602182738173873287a1826161a58173703287a1a6212130321061a58573a273817387a1a62186212130321061a5a2738273817387a1a6212130321081732173615287a140312130321043a7a27352738173217387a1a37153717031 1 7 (-32734854658264) box27686_14_gram637 box27686_14_gram638
private theorem box27686_14_gram636_checked : box27686_14_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram636_run box27686_14_gram636_left_eq box27686_14_gram636_right_eq box27686_14_gram637_checked box27686_14_gram638_checked

private def box27686_14_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram635_right.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a273817387a1a621321061a5a6212130321061a5a62161a5a62161a5a273817387a1a6212130321061a5a2738173a6537653635221303210527321303210217387a1a371))).map Grid.toRows)
private def box27686_14_gram639_run0 : Option (Grid 12) := box27686_14_gram639_run0Rows.map Grid.ofRows
private theorem box27686_14_gram639_run0_eq : (box27686_14_gram635_right.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a273817387a1a621321061a5a6212130321061a5a62161a5a62161a5a273817387a1a6212130321061a5a2738173a6537653635221303210527321303210217387a1a371)) = box27686_14_gram639_run0 := by decide +kernel

private def box27686_14_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram639_run0.bind (run row27686Orientation.signs 19 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a2738173))).map Grid.toRows)
private def box27686_14_gram639_run32 : Option (Grid 12) := box27686_14_gram639_run32Rows.map Grid.ofRows
private theorem box27686_14_gram639_run32_eq : (box27686_14_gram639_run0.bind (run row27686Orientation.signs 19 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a2738173)) = box27686_14_gram639_run32 := by decide +kernel

private theorem box27686_14_gram639_run : box27686_14_gram635_right.bind (run row27686Orientation.signs 51 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a273817387a1a621321061a5a6212130321061a5a62161a5a62161a5a273817387a1a6212130321061a5a2738173a6537653635221303210527321303210217387a1a371) = box27686_14_gram639_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a273817387a1a621321061a5a6212130321061a5a62161a5a62161a5a273817387a1a6212130321061a5a2738173a6537653635221303210527321303210217387a1a371 box27686_14_gram639_run0_eq (box27686_14_gram639_run32_eq)

private def box27686_14_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram639_run32 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram639_left : Option (Grid 12) := box27686_14_gram639_leftRows.map Grid.ofRows
private theorem box27686_14_gram639_left_eq : splitChild? row27686Orientation.signs box27686_14_gram639_run32 0 0 1 7 (-32734854658264) false = box27686_14_gram639_left := by decide +kernel

private def box27686_14_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram639_run32 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram639_right : Option (Grid 12) := box27686_14_gram639_rightRows.map Grid.ofRows
private theorem box27686_14_gram639_right_eq : splitChild? row27686Orientation.signs box27686_14_gram639_run32 0 0 1 7 (-32734854658264) true = box27686_14_gram639_right := by decide +kernel

private def box27686_14_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram639_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671973176216321984096b8617584938473914387a18671437140317621984084a743a761758173807387a175a1a471847170317621))).map Grid.toRows)
private def box27686_14_gram640_run0 : Option (Grid 12) := box27686_14_gram640_run0Rows.map Grid.ofRows
private theorem box27686_14_gram640_run0_eq : (box27686_14_gram639_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671973176216321984096b8617584938473914387a18671437140317621984084a743a761758173807387a175a1a471847170317621)) = box27686_14_gram640_run0 := by decide +kernel

private theorem box27686_14_gram640_run : box27686_14_gram639_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718671973176216321984096b8617584938473914387a18671437140317621984084a743a761758173807387a175a1a471847170317621) = box27686_14_gram640_run0 :=
  box27686_14_gram640_run0_eq

def box27686_14_gram640 : Tree 12 := .close 32 0x63b996b8b39898b696718671973176216321984096b8617584938473914387a18671437140317621984084a743a761758173807387a175a1a471847170317621
private theorem box27686_14_gram640_checked : box27686_14_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram640_run (by decide +kernel)

private def box27686_14_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram639_right.bind (run row27686Orientation.signs 32 0x632161302130321063b8b3a6ba86218661a561758273817360728732763287a1a681768186716371826176212130321063a8a685617585738273817387a1a67186718571537176212130321061758173217387a175a1a37170317621))).map Grid.toRows)
private def box27686_14_gram641_run0 : Option (Grid 12) := box27686_14_gram641_run0Rows.map Grid.ofRows
private theorem box27686_14_gram641_run0_eq : (box27686_14_gram639_right.bind (run row27686Orientation.signs 32 0x632161302130321063b8b3a6ba86218661a561758273817360728732763287a1a681768186716371826176212130321063a8a685617585738273817387a1a67186718571537176212130321061758173217387a175a1a37170317621)) = box27686_14_gram641_run0 := by decide +kernel

private def box27686_14_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram641_run0.bind (run row27686Orientation.signs 14 0x632161302130321063b8b3a6ba86218661a561758273817360728732))).map Grid.toRows)
private def box27686_14_gram641_run32 : Option (Grid 12) := box27686_14_gram641_run32Rows.map Grid.ofRows
private theorem box27686_14_gram641_run32_eq : (box27686_14_gram641_run0.bind (run row27686Orientation.signs 14 0x632161302130321063b8b3a6ba86218661a561758273817360728732)) = box27686_14_gram641_run32 := by decide +kernel

private theorem box27686_14_gram641_run : box27686_14_gram639_right.bind (run row27686Orientation.signs 46 0x632161302130321063b8b3a6ba86218661a561758273817360728732763287a1a681768186716371826176212130321063a8a685617585738273817387a1a67186718571537176212130321061758173217387a175a1a37170317621) = box27686_14_gram641_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x632161302130321063b8b3a6ba86218661a561758273817360728732763287a1a681768186716371826176212130321063a8a685617585738273817387a1a67186718571537176212130321061758173217387a175a1a37170317621 box27686_14_gram641_run0_eq (box27686_14_gram641_run32_eq)

def box27686_14_gram641 : Tree 12 := .close 46 0x632161302130321063b8b3a6ba86218661a561758273817360728732763287a1a681768186716371826176212130321063a8a685617585738273817387a1a67186718571537176212130321061758173217387a175a1a37170317621
private theorem box27686_14_gram641_checked : box27686_14_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram639_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram641_run (by decide +kernel)

def box27686_14_gram639 : Tree 12 := .split 51 0x61a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5a273817387a1a621321061a5a6212130321061a5a62161a5a62161a5a273817387a1a6212130321061a5a2738173a6537653635221303210527321303210217387a1a371 1 7 (-32734854658264) box27686_14_gram640 box27686_14_gram641
private theorem box27686_14_gram639_checked : box27686_14_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram639_run box27686_14_gram639_left_eq box27686_14_gram639_right_eq box27686_14_gram640_checked box27686_14_gram641_checked

def box27686_14_gram635 : Tree 12 := .split 6 0x537187a3637275a1a471a371 3 7 (51003243083561) box27686_14_gram636 box27686_14_gram639
private theorem box27686_14_gram635_checked : box27686_14_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram635_run box27686_14_gram635_left_eq box27686_14_gram635_right_eq box27686_14_gram636_checked box27686_14_gram639_checked

def box27686_14_gram629 : Tree 12 := .split 14 0x21303210217321303210217321303210217321303210213032102173 1 10 (90676120585678) box27686_14_gram630 box27686_14_gram635
theorem box27686_14_gram629_checked : box27686_14_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram619_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram629_run box27686_14_gram629_left_eq box27686_14_gram629_right_eq box27686_14_gram630_checked box27686_14_gram635_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
