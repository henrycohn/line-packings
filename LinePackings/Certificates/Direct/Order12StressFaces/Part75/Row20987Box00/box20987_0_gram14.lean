module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.Bounds

/-! # Gram checks for row 20987 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram0_right.bind (run row20987Orientation.signs 4 0x7054541070325021))).map Grid.toRows)
private def box20987_0_gram14_run0 : Option (Grid 12) := box20987_0_gram14_run0Rows.map Grid.ofRows
private theorem box20987_0_gram14_run0_eq : (box20987_0_gram0_right.bind (run row20987Orientation.signs 4 0x7054541070325021)) = box20987_0_gram14_run0 := by decide +kernel

private theorem box20987_0_gram14_run : box20987_0_gram0_right.bind (run row20987Orientation.signs 4 0x7054541070325021) = box20987_0_gram14_run0 :=
  box20987_0_gram14_run0_eq

private def box20987_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram14_run0 0 0 0 11 (132436299326540) false).map Grid.toRows)
private def box20987_0_gram14_left : Option (Grid 12) := box20987_0_gram14_leftRows.map Grid.ofRows
private theorem box20987_0_gram14_left_eq : splitChild? row20987Orientation.signs box20987_0_gram14_run0 0 0 0 11 (132436299326540) false = box20987_0_gram14_left := by decide +kernel

private def box20987_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram14_run0 0 0 0 11 (132436299326540) true).map Grid.toRows)
private def box20987_0_gram14_right : Option (Grid 12) := box20987_0_gram14_rightRows.map Grid.ofRows
private theorem box20987_0_gram14_right_eq : splitChild? row20987Orientation.signs box20987_0_gram14_run0 0 0 0 11 (132436299326540) true = box20987_0_gram14_right := by decide +kernel

private theorem box20987_0_gram15_run : box20987_0_gram14_left.bind (run row20987Orientation.signs 0 0x0) = box20987_0_gram14_left :=
  run_from_zero row20987Orientation.signs 0 box20987_0_gram14_left

private def box20987_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram14_left 0 0 0 7 (89512291284735) false).map Grid.toRows)
private def box20987_0_gram15_left : Option (Grid 12) := box20987_0_gram15_leftRows.map Grid.ofRows
private theorem box20987_0_gram15_left_eq : splitChild? row20987Orientation.signs box20987_0_gram14_left 0 0 0 7 (89512291284735) false = box20987_0_gram15_left := by decide +kernel

private def box20987_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram14_left 0 0 0 7 (89512291284735) true).map Grid.toRows)
private def box20987_0_gram15_right : Option (Grid 12) := box20987_0_gram15_rightRows.map Grid.ofRows
private theorem box20987_0_gram15_right_eq : splitChild? row20987Orientation.signs box20987_0_gram14_left 0 0 0 7 (89512291284735) true = box20987_0_gram15_right := by decide +kernel

private def box20987_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_0_gram16_run0 : Option (Grid 12) := box20987_0_gram16_run0Rows.map Grid.ofRows
private theorem box20987_0_gram16_run0_eq : (box20987_0_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_0_gram16_run0 := by decide +kernel

private theorem box20987_0_gram16_run : box20987_0_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_0_gram16_run0 :=
  box20987_0_gram16_run0_eq

def box20987_0_gram16 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_0_gram16_checked : box20987_0_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram16_run (by decide +kernel)

private def box20987_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram15_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_0_gram17_run0 : Option (Grid 12) := box20987_0_gram17_run0Rows.map Grid.ofRows
private theorem box20987_0_gram17_run0_eq : (box20987_0_gram15_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_0_gram17_run0 := by decide +kernel

private theorem box20987_0_gram17_run : box20987_0_gram15_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_0_gram17_run0 :=
  box20987_0_gram17_run0_eq

private def box20987_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram17_run0 0 0 0 11 (96575789467087) false).map Grid.toRows)
private def box20987_0_gram17_left : Option (Grid 12) := box20987_0_gram17_leftRows.map Grid.ofRows
private theorem box20987_0_gram17_left_eq : splitChild? row20987Orientation.signs box20987_0_gram17_run0 0 0 0 11 (96575789467087) false = box20987_0_gram17_left := by decide +kernel

private def box20987_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram17_run0 0 0 0 11 (96575789467087) true).map Grid.toRows)
private def box20987_0_gram17_right : Option (Grid 12) := box20987_0_gram17_rightRows.map Grid.ofRows
private theorem box20987_0_gram17_right_eq : splitChild? row20987Orientation.signs box20987_0_gram17_run0 0 0 0 11 (96575789467087) true = box20987_0_gram17_right := by decide +kernel

private theorem box20987_0_gram18_run : box20987_0_gram17_left.bind (run row20987Orientation.signs 0 0x0) = box20987_0_gram17_left :=
  run_from_zero row20987Orientation.signs 0 box20987_0_gram17_left

private def box20987_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram17_left 0 0 0 7 (112162944191957) false).map Grid.toRows)
private def box20987_0_gram18_left : Option (Grid 12) := box20987_0_gram18_leftRows.map Grid.ofRows
private theorem box20987_0_gram18_left_eq : splitChild? row20987Orientation.signs box20987_0_gram17_left 0 0 0 7 (112162944191957) false = box20987_0_gram18_left := by decide +kernel

private def box20987_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram17_left 0 0 0 7 (112162944191957) true).map Grid.toRows)
private def box20987_0_gram18_right : Option (Grid 12) := box20987_0_gram18_rightRows.map Grid.ofRows
private theorem box20987_0_gram18_right_eq : splitChild? row20987Orientation.signs box20987_0_gram17_left 0 0 0 7 (112162944191957) true = box20987_0_gram18_right := by decide +kernel

private def box20987_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram18_left.bind (run row20987Orientation.signs 32 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b540654063407140614050747354715470548043605284b0b4705470754054106574507480b36573b47380738463637260727532547153717541b37032707640734071407130))).map Grid.toRows)
private def box20987_0_gram19_run0 : Option (Grid 12) := box20987_0_gram19_run0Rows.map Grid.ofRows
private theorem box20987_0_gram19_run0_eq : (box20987_0_gram18_left.bind (run row20987Orientation.signs 32 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b540654063407140614050747354715470548043605284b0b4705470754054106574507480b36573b47380738463637260727532547153717541b37032707640734071407130)) = box20987_0_gram19_run0 := by decide +kernel

private def box20987_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram19_run0.bind (run row20987Orientation.signs 32 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b54065406340))).map Grid.toRows)
private def box20987_0_gram19_run32 : Option (Grid 12) := box20987_0_gram19_run32Rows.map Grid.ofRows
private theorem box20987_0_gram19_run32_eq : (box20987_0_gram19_run0.bind (run row20987Orientation.signs 32 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b54065406340)) = box20987_0_gram19_run32 := by decide +kernel

private def box20987_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram19_run32.bind (run row20987Orientation.signs 18 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270))).map Grid.toRows)
private def box20987_0_gram19_run64 : Option (Grid 12) := box20987_0_gram19_run64Rows.map Grid.ofRows
private theorem box20987_0_gram19_run64_eq : (box20987_0_gram19_run32.bind (run row20987Orientation.signs 18 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270)) = box20987_0_gram19_run64 := by decide +kernel

private theorem box20987_0_gram19_run : box20987_0_gram18_left.bind (run row20987Orientation.signs 82 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b540654063407140614050747354715470548043605284b0b4705470754054106574507480b36573b47380738463637260727532547153717541b37032707640734071407130) = box20987_0_gram19_run64 :=
  run_from_eq row20987Orientation.signs 32 50 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b540654063407140614050747354715470548043605284b0b4705470754054106574507480b36573b47380738463637260727532547153717541b37032707640734071407130 box20987_0_gram19_run0_eq (run_from_eq row20987Orientation.signs 32 18 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b54065406340 box20987_0_gram19_run32_eq (box20987_0_gram19_run64_eq))

def box20987_0_gram19 : Tree 12 := .close 82 0x108585b480b485a4a584b5745074845385438143804375325371806184b0b47054703270b5407140614085a6a486b47565747354705486738173807384636543637260726052753253718761806187b086b084b0b670b470547032707640b540654063407140614050747354715470548043605284b0b4705470754054106574507480b36573b47380738463637260727532547153717541b37032707640734071407130
private theorem box20987_0_gram19_checked : box20987_0_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram19_run (by decide +kernel)

private def box20987_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram18_right.bind (run row20987Orientation.signs 19 0xb273b470b3407032b4703270b4607364b6707640634061407130607270323270764073407320))).map Grid.toRows)
private def box20987_0_gram20_run0 : Option (Grid 12) := box20987_0_gram20_run0Rows.map Grid.ofRows
private theorem box20987_0_gram20_run0_eq : (box20987_0_gram18_right.bind (run row20987Orientation.signs 19 0xb273b470b3407032b4703270b4607364b6707640634061407130607270323270764073407320)) = box20987_0_gram20_run0 := by decide +kernel

private theorem box20987_0_gram20_run : box20987_0_gram18_right.bind (run row20987Orientation.signs 19 0xb273b470b3407032b4703270b4607364b6707640634061407130607270323270764073407320) = box20987_0_gram20_run0 :=
  box20987_0_gram20_run0_eq

private def box20987_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram20_run0 0 0 0 11 (78645534537360) false).map Grid.toRows)
private def box20987_0_gram20_left : Option (Grid 12) := box20987_0_gram20_leftRows.map Grid.ofRows
private theorem box20987_0_gram20_left_eq : splitChild? row20987Orientation.signs box20987_0_gram20_run0 0 0 0 11 (78645534537360) false = box20987_0_gram20_left := by decide +kernel

private def box20987_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram20_run0 0 0 0 11 (78645534537360) true).map Grid.toRows)
private def box20987_0_gram20_right : Option (Grid 12) := box20987_0_gram20_rightRows.map Grid.ofRows
private theorem box20987_0_gram20_right_eq : splitChild? row20987Orientation.signs box20987_0_gram20_run0 0 0 0 11 (78645534537360) true = box20987_0_gram20_right := by decide +kernel

private def box20987_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram20_left.bind (run row20987Orientation.signs 32 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b082b032b0b370b270b64076407140b130213093b893b797b591b59175736480b3b573b2732173b53275327032806132b0b470b370b2707640b340b1407140b130))).map Grid.toRows)
private def box20987_0_gram21_run0 : Option (Grid 12) := box20987_0_gram21_run0Rows.map Grid.ofRows
private theorem box20987_0_gram21_run0_eq : (box20987_0_gram20_left.bind (run row20987Orientation.signs 32 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b082b032b0b370b270b64076407140b130213093b893b797b591b59175736480b3b573b2732173b53275327032806132b0b470b370b2707640b340b1407140b130)) = box20987_0_gram21_run0 := by decide +kernel

private def box20987_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram21_run0.bind (run row20987Orientation.signs 22 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b0))).map Grid.toRows)
private def box20987_0_gram21_run32 : Option (Grid 12) := box20987_0_gram21_run32Rows.map Grid.ofRows
private theorem box20987_0_gram21_run32_eq : (box20987_0_gram21_run0.bind (run row20987Orientation.signs 22 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b0)) = box20987_0_gram21_run32 := by decide +kernel

private theorem box20987_0_gram21_run : box20987_0_gram20_left.bind (run row20987Orientation.signs 54 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b082b032b0b370b270b64076407140b130213093b893b797b591b59175736480b3b573b2732173b53275327032806132b0b470b370b2707640b340b1407140b130) = box20987_0_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 22 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b082b032b0b370b270b64076407140b130213093b893b797b591b59175736480b3b573b2732173b53275327032806132b0b470b370b2707640b340b1407140b130 box20987_0_gram21_run0_eq (box20987_0_gram21_run32_eq)

def box20987_0_gram21 : Tree 12 := .close 54 0x975397b193719341b13075b993b891b798a6917573649753b382b532753297b196b194b19871826187b086b082b032b0b370b270b64076407140b130213093b893b797b591b59175736480b3b573b2732173b53275327032806132b0b470b370b2707640b340b1407140b130
private theorem box20987_0_gram21_checked : box20987_0_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram21_run (by decide +kernel)

private def box20987_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram20_right.bind (run row20987Orientation.signs 32 0x85b998a6b5738573b532753296b1982187b086b082b0b13091b592759175736480b3b683b5732173b382b532826186b082b032b0b370b270b6407640b34071408230b130213080b375327032806132b0b470b370b270))).map Grid.toRows)
private def box20987_0_gram22_run0 : Option (Grid 12) := box20987_0_gram22_run0Rows.map Grid.ofRows
private theorem box20987_0_gram22_run0_eq : (box20987_0_gram20_right.bind (run row20987Orientation.signs 32 0x85b998a6b5738573b532753296b1982187b086b082b0b13091b592759175736480b3b683b5732173b382b532826186b082b032b0b370b270b6407640b34071408230b130213080b375327032806132b0b470b370b270)) = box20987_0_gram22_run0 := by decide +kernel

private def box20987_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram22_run0.bind (run row20987Orientation.signs 11 0x85b998a6b5738573b532753296b1982187b086b082b0))).map Grid.toRows)
private def box20987_0_gram22_run32 : Option (Grid 12) := box20987_0_gram22_run32Rows.map Grid.ofRows
private theorem box20987_0_gram22_run32_eq : (box20987_0_gram22_run0.bind (run row20987Orientation.signs 11 0x85b998a6b5738573b532753296b1982187b086b082b0)) = box20987_0_gram22_run32 := by decide +kernel

private theorem box20987_0_gram22_run : box20987_0_gram20_right.bind (run row20987Orientation.signs 43 0x85b998a6b5738573b532753296b1982187b086b082b0b13091b592759175736480b3b683b5732173b382b532826186b082b032b0b370b270b6407640b34071408230b130213080b375327032806132b0b470b370b270) = box20987_0_gram22_run32 :=
  run_from_eq row20987Orientation.signs 32 11 0x85b998a6b5738573b532753296b1982187b086b082b0b13091b592759175736480b3b683b5732173b382b532826186b082b032b0b370b270b6407640b34071408230b130213080b375327032806132b0b470b370b270 box20987_0_gram22_run0_eq (box20987_0_gram22_run32_eq)

def box20987_0_gram22 : Tree 12 := .close 43 0x85b998a6b5738573b532753296b1982187b086b082b0b13091b592759175736480b3b683b5732173b382b532826186b082b032b0b370b270b6407640b34071408230b130213080b375327032806132b0b470b370b270
private theorem box20987_0_gram22_checked : box20987_0_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box20987_0_gram22_run (by decide +kernel)

def box20987_0_gram20 : Tree 12 := .split 19 0xb273b470b3407032b4703270b4607364b6707640634061407130607270323270764073407320 0 11 (78645534537360) box20987_0_gram21 box20987_0_gram22
private theorem box20987_0_gram20_checked : box20987_0_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram20_run box20987_0_gram20_left_eq box20987_0_gram20_right_eq box20987_0_gram21_checked box20987_0_gram22_checked

def box20987_0_gram18 : Tree 12 := .split 0 0x0 0 7 (112162944191957) box20987_0_gram19 box20987_0_gram20
private theorem box20987_0_gram18_checked : box20987_0_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box20987_0_gram18_run box20987_0_gram18_left_eq box20987_0_gram18_right_eq box20987_0_gram19_checked box20987_0_gram20_checked

private def box20987_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram17_right.bind (run row20987Orientation.signs 1 0xb340))).map Grid.toRows)
private def box20987_0_gram23_run0 : Option (Grid 12) := box20987_0_gram23_run0Rows.map Grid.ofRows
private theorem box20987_0_gram23_run0_eq : (box20987_0_gram17_right.bind (run row20987Orientation.signs 1 0xb340)) = box20987_0_gram23_run0 := by decide +kernel

private theorem box20987_0_gram23_run : box20987_0_gram17_right.bind (run row20987Orientation.signs 1 0xb340) = box20987_0_gram23_run0 :=
  box20987_0_gram23_run0_eq

private def box20987_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram23_run0 0 0 0 7 (112162944191957) false).map Grid.toRows)
private def box20987_0_gram23_left : Option (Grid 12) := box20987_0_gram23_leftRows.map Grid.ofRows
private theorem box20987_0_gram23_left_eq : splitChild? row20987Orientation.signs box20987_0_gram23_run0 0 0 0 7 (112162944191957) false = box20987_0_gram23_left := by decide +kernel

private def box20987_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram23_run0 0 0 0 7 (112162944191957) true).map Grid.toRows)
private def box20987_0_gram23_right : Option (Grid 12) := box20987_0_gram23_rightRows.map Grid.ofRows
private theorem box20987_0_gram23_right_eq : splitChild? row20987Orientation.signs box20987_0_gram23_run0 0 0 0 7 (112162944191957) true = box20987_0_gram23_right := by decide +kernel

private def box20987_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram23_left.bind (run row20987Orientation.signs 32 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640b540b3406340b14071407354715470548043605284b0b470547075406574507480b36573b4738073637260727532547153717541b37032707640734071407130))).map Grid.toRows)
private def box20987_0_gram24_run0 : Option (Grid 12) := box20987_0_gram24_run0Rows.map Grid.ofRows
private theorem box20987_0_gram24_run0_eq : (box20987_0_gram23_left.bind (run row20987Orientation.signs 32 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640b540b3406340b14071407354715470548043605284b0b470547075406574507480b36573b4738073637260727532547153717541b37032707640734071407130)) = box20987_0_gram24_run0 := by decide +kernel

private def box20987_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram24_run0.bind (run row20987Orientation.signs 19 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640))).map Grid.toRows)
private def box20987_0_gram24_run32 : Option (Grid 12) := box20987_0_gram24_run32Rows.map Grid.ofRows
private theorem box20987_0_gram24_run32_eq : (box20987_0_gram24_run0.bind (run row20987Orientation.signs 19 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640)) = box20987_0_gram24_run32 := by decide +kernel

private theorem box20987_0_gram24_run : box20987_0_gram23_left.bind (run row20987Orientation.signs 51 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640b540b3406340b14071407354715470548043605284b0b470547075406574507480b36573b4738073637260727532547153717541b37032707640734071407130) = box20987_0_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 19 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640b540b3406340b14071407354715470548043605284b0b470547075406574507480b36573b4738073637260727532547153717541b37032707640734071407130 box20987_0_gram24_run0_eq (box20987_0_gram24_run32_eq)

def box20987_0_gram24 : Tree 12 := .close 51 0x543153b854a885a6a48665748673857384638643654363727532b571537187b084b032707640b540b3406340b14071407354715470548043605284b0b470547075406574507480b36573b4738073637260727532547153717541b37032707640734071407130
private theorem box20987_0_gram24_checked : box20987_0_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram24_run (by decide +kernel)

private def box20987_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram23_right.bind (run row20987Orientation.signs 32 0x86b1a364b683b2732173b470b370b160b340a4637032b4703270b460a3647364827384638643b6707640634071406140b1307130607270323270764073407320))).map Grid.toRows)
private def box20987_0_gram25_run0 : Option (Grid 12) := box20987_0_gram25_run0Rows.map Grid.ofRows
private theorem box20987_0_gram25_run0_eq : (box20987_0_gram23_right.bind (run row20987Orientation.signs 32 0x86b1a364b683b2732173b470b370b160b340a4637032b4703270b460a3647364827384638643b6707640634071406140b1307130607270323270764073407320)) = box20987_0_gram25_run0 := by decide +kernel

private theorem box20987_0_gram25_run : box20987_0_gram23_right.bind (run row20987Orientation.signs 32 0x86b1a364b683b2732173b470b370b160b340a4637032b4703270b460a3647364827384638643b6707640634071406140b1307130607270323270764073407320) = box20987_0_gram25_run0 :=
  box20987_0_gram25_run0_eq

private def box20987_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram25_run0 0 0 0 11 (114506044396813) false).map Grid.toRows)
private def box20987_0_gram25_left : Option (Grid 12) := box20987_0_gram25_leftRows.map Grid.ofRows
private theorem box20987_0_gram25_left_eq : splitChild? row20987Orientation.signs box20987_0_gram25_run0 0 0 0 11 (114506044396813) false = box20987_0_gram25_left := by decide +kernel

private def box20987_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram25_run0 0 0 0 11 (114506044396813) true).map Grid.toRows)
private def box20987_0_gram25_right : Option (Grid 12) := box20987_0_gram25_rightRows.map Grid.ofRows
private theorem box20987_0_gram25_right_eq : splitChild? row20987Orientation.signs box20987_0_gram25_run0 0 0 0 11 (114506044396813) true = box20987_0_gram25_right := by decide +kernel

private def box20987_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram25_left.bind (run row20987Orientation.signs 32 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b27386438043b382753270328261806187b086b084b082b032b0b470b270b640764071402130736480b3b683b38270328261806182b032b0b470b370b2707640b3402130))).map Grid.toRows)
private def box20987_0_gram26_run0 : Option (Grid 12) := box20987_0_gram26_run0Rows.map Grid.ofRows
private theorem box20987_0_gram26_run0_eq : (box20987_0_gram25_left.bind (run row20987Orientation.signs 32 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b27386438043b382753270328261806187b086b084b082b032b0b470b270b640764071402130736480b3b683b38270328261806182b032b0b470b370b2707640b3402130)) = box20987_0_gram26_run0 := by decide +kernel

private def box20987_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram26_run0.bind (run row20987Orientation.signs 24 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b2738643))).map Grid.toRows)
private def box20987_0_gram26_run32 : Option (Grid 12) := box20987_0_gram26_run32Rows.map Grid.ofRows
private theorem box20987_0_gram26_run32_eq : (box20987_0_gram26_run0.bind (run row20987Orientation.signs 24 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b2738643)) = box20987_0_gram26_run32 := by decide +kernel

private theorem box20987_0_gram26_run : box20987_0_gram25_left.bind (run row20987Orientation.signs 56 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b27386438043b382753270328261806187b086b084b082b032b0b470b270b640764071402130736480b3b683b38270328261806182b032b0b470b370b2707640b3402130) = box20987_0_gram26_run32 :=
  run_from_eq row20987Orientation.signs 32 24 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b27386438043b382753270328261806187b086b084b082b032b0b470b270b640764071402130736480b3b683b38270328261806182b032b0b470b370b2707640b3402130 box20987_0_gram26_run0_eq (box20987_0_gram26_run32_eq)

def box20987_0_gram26 : Tree 12 := .close 56 0x63a8a375a584a764a783a573857386437532547187b084b032b0b47085b9a486a386a375a7647364a783b573b27386438043b382753270328261806187b086b084b082b032b0b470b270b640764071402130736480b3b683b38270328261806182b032b0b470b370b2707640b3402130
private theorem box20987_0_gram26_checked : box20987_0_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram26_run (by decide +kernel)

private def box20987_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram25_right.bind (run row20987Orientation.signs 32 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084a764a783a083b573b273817386438043753287b1b68184b032b0b270b340b130a486a386736486738173807387b1806187b0b470b370b1607640b3407140b130))).map Grid.toRows)
private def box20987_0_gram27_run0 : Option (Grid 12) := box20987_0_gram27_run0Rows.map Grid.ofRows
private theorem box20987_0_gram27_run0_eq : (box20987_0_gram25_right.bind (run row20987Orientation.signs 32 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084a764a783a083b573b273817386438043753287b1b68184b032b0b270b340b130a486a386736486738173807387b1806187b0b470b370b1607640b3407140b130)) = box20987_0_gram27_run0 := by decide +kernel

private def box20987_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram27_run0.bind (run row20987Orientation.signs 18 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084))).map Grid.toRows)
private def box20987_0_gram27_run32 : Option (Grid 12) := box20987_0_gram27_run32Rows.map Grid.ofRows
private theorem box20987_0_gram27_run32_eq : (box20987_0_gram27_run0.bind (run row20987Orientation.signs 18 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084)) = box20987_0_gram27_run32 := by decide +kernel

private theorem box20987_0_gram27_run : box20987_0_gram25_right.bind (run row20987Orientation.signs 50 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084a764a783a083b573b273817386438043753287b1b68184b032b0b270b340b130a486a386736486738173807387b1806187b0b470b370b1607640b3407140b130) = box20987_0_gram27_run32 :=
  run_from_eq row20987Orientation.signs 32 18 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084a764a783a083b573b273817386438043753287b1b68184b032b0b270b340b130a486a386736486738173807387b1806187b0b470b370b1607640b3407140b130 box20987_0_gram27_run0_eq (box20987_0_gram27_run32_eq)

def box20987_0_gram27 : Tree 12 := .close 50 0xa376a785a375a783a5738573a762753287b132b0a260b160b13085b9b387a386a375a084a764a783a083b573b273817386438043753287b1b68184b032b0b270b340b130a486a386736486738173807387b1806187b0b470b370b1607640b3407140b130
private theorem box20987_0_gram27_checked : box20987_0_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box20987_0_gram27_run (by decide +kernel)

def box20987_0_gram25 : Tree 12 := .split 32 0x86b1a364b683b2732173b470b370b160b340a4637032b4703270b460a3647364827384638643b6707640634071406140b1307130607270323270764073407320 0 11 (114506044396813) box20987_0_gram26 box20987_0_gram27
private theorem box20987_0_gram25_checked : box20987_0_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram25_run box20987_0_gram25_left_eq box20987_0_gram25_right_eq box20987_0_gram26_checked box20987_0_gram27_checked

def box20987_0_gram23 : Tree 12 := .split 1 0xb340 0 7 (112162944191957) box20987_0_gram24 box20987_0_gram25
private theorem box20987_0_gram23_checked : box20987_0_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram23_run box20987_0_gram23_left_eq box20987_0_gram23_right_eq box20987_0_gram24_checked box20987_0_gram25_checked

def box20987_0_gram17 : Tree 12 := .split 2 0xb672b270 0 11 (96575789467087) box20987_0_gram18 box20987_0_gram23
private theorem box20987_0_gram17_checked : box20987_0_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram17_run box20987_0_gram17_left_eq box20987_0_gram17_right_eq box20987_0_gram18_checked box20987_0_gram23_checked

def box20987_0_gram15 : Tree 12 := .split 0 0x0 0 7 (89512291284735) box20987_0_gram16 box20987_0_gram17
private theorem box20987_0_gram15_checked : box20987_0_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box20987_0_gram15_run box20987_0_gram15_left_eq box20987_0_gram15_right_eq box20987_0_gram16_checked box20987_0_gram17_checked

private def box20987_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram14_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
private def box20987_0_gram28_run0 : Option (Grid 12) := box20987_0_gram28_run0Rows.map Grid.ofRows
private theorem box20987_0_gram28_run0_eq : (box20987_0_gram14_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_0_gram28_run0 := by decide +kernel

private theorem box20987_0_gram28_run : box20987_0_gram14_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_0_gram28_run0 :=
  box20987_0_gram28_run0_eq

private def box20987_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram28_run0 0 0 0 7 (89512291284735) false).map Grid.toRows)
private def box20987_0_gram28_left : Option (Grid 12) := box20987_0_gram28_leftRows.map Grid.ofRows
private theorem box20987_0_gram28_left_eq : splitChild? row20987Orientation.signs box20987_0_gram28_run0 0 0 0 7 (89512291284735) false = box20987_0_gram28_left := by decide +kernel

private def box20987_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram28_run0 0 0 0 7 (89512291284735) true).map Grid.toRows)
private def box20987_0_gram28_right : Option (Grid 12) := box20987_0_gram28_rightRows.map Grid.ofRows
private theorem box20987_0_gram28_right_eq : splitChild? row20987Orientation.signs box20987_0_gram28_run0 0 0 0 7 (89512291284735) true = box20987_0_gram28_right := by decide +kernel

private def box20987_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram28_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_0_gram29_run0 : Option (Grid 12) := box20987_0_gram29_run0Rows.map Grid.ofRows
private theorem box20987_0_gram29_run0_eq : (box20987_0_gram28_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_0_gram29_run0 := by decide +kernel

private theorem box20987_0_gram29_run : box20987_0_gram28_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_0_gram29_run0 :=
  box20987_0_gram29_run0_eq

def box20987_0_gram29 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_0_gram29_checked : box20987_0_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram29_run (by decide +kernel)

private def box20987_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram28_right.bind (run row20987Orientation.signs 4 0xb375736480737640))).map Grid.toRows)
private def box20987_0_gram30_run0 : Option (Grid 12) := box20987_0_gram30_run0Rows.map Grid.ofRows
private theorem box20987_0_gram30_run0_eq : (box20987_0_gram28_right.bind (run row20987Orientation.signs 4 0xb375736480737640)) = box20987_0_gram30_run0 := by decide +kernel

private theorem box20987_0_gram30_run : box20987_0_gram28_right.bind (run row20987Orientation.signs 4 0xb375736480737640) = box20987_0_gram30_run0 :=
  box20987_0_gram30_run0_eq

private def box20987_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram30_run0 0 0 0 11 (168296809185993) false).map Grid.toRows)
private def box20987_0_gram30_left : Option (Grid 12) := box20987_0_gram30_leftRows.map Grid.ofRows
private theorem box20987_0_gram30_left_eq : splitChild? row20987Orientation.signs box20987_0_gram30_run0 0 0 0 11 (168296809185993) false = box20987_0_gram30_left := by decide +kernel

private def box20987_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram30_run0 0 0 0 11 (168296809185993) true).map Grid.toRows)
private def box20987_0_gram30_right : Option (Grid 12) := box20987_0_gram30_rightRows.map Grid.ofRows
private theorem box20987_0_gram30_right_eq : splitChild? row20987Orientation.signs box20987_0_gram30_run0 0 0 0 11 (168296809185993) true = box20987_0_gram30_right := by decide +kernel

private def box20987_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram30_left.bind (run row20987Orientation.signs 5 0xb130b672b370b270b340))).map Grid.toRows)
private def box20987_0_gram31_run0 : Option (Grid 12) := box20987_0_gram31_run0Rows.map Grid.ofRows
private theorem box20987_0_gram31_run0_eq : (box20987_0_gram30_left.bind (run row20987Orientation.signs 5 0xb130b672b370b270b340)) = box20987_0_gram31_run0 := by decide +kernel

private theorem box20987_0_gram31_run : box20987_0_gram30_left.bind (run row20987Orientation.signs 5 0xb130b672b370b270b340) = box20987_0_gram31_run0 :=
  box20987_0_gram31_run0_eq

private def box20987_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram31_run0 0 0 0 7 (112162944191957) false).map Grid.toRows)
private def box20987_0_gram31_left : Option (Grid 12) := box20987_0_gram31_leftRows.map Grid.ofRows
private theorem box20987_0_gram31_left_eq : splitChild? row20987Orientation.signs box20987_0_gram31_run0 0 0 0 7 (112162944191957) false = box20987_0_gram31_left := by decide +kernel

private def box20987_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram31_run0 0 0 0 7 (112162944191957) true).map Grid.toRows)
private def box20987_0_gram31_right : Option (Grid 12) := box20987_0_gram31_rightRows.map Grid.ofRows
private theorem box20987_0_gram31_right_eq : splitChild? row20987Orientation.signs box20987_0_gram31_run0 0 0 0 7 (112162944191957) true = box20987_0_gram31_right := by decide +kernel

private def box20987_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram31_left.bind (run row20987Orientation.signs 32 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670b470547075406140b1305410a3b8b17565746174507480b36573b4738073846363726072753286b1867154715371754187b0b670b37032707640734071407130))).map Grid.toRows)
private def box20987_0_gram32_run0 : Option (Grid 12) := box20987_0_gram32_run0Rows.map Grid.ofRows
private theorem box20987_0_gram32_run0_eq : (box20987_0_gram31_left.bind (run row20987Orientation.signs 32 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670b470547075406140b1305410a3b8b17565746174507480b36573b4738073846363726072753286b1867154715371754187b0b670b37032707640734071407130)) = box20987_0_gram32_run0 := by decide +kernel

private def box20987_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram32_run0.bind (run row20987Orientation.signs 32 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670))).map Grid.toRows)
private def box20987_0_gram32_run32 : Option (Grid 12) := box20987_0_gram32_run32Rows.map Grid.ofRows
private theorem box20987_0_gram32_run32_eq : (box20987_0_gram32_run0.bind (run row20987Orientation.signs 32 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670)) = box20987_0_gram32_run32 := by decide +kernel

private theorem box20987_0_gram32_run : box20987_0_gram31_left.bind (run row20987Orientation.signs 64 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670b470547075406140b1305410a3b8b17565746174507480b36573b4738073846363726072753286b1867154715371754187b0b670b37032707640734071407130) = box20987_0_gram32_run32 :=
  run_from_eq row20987Orientation.signs 32 32 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670b470547075406140b1305410a3b8b17565746174507480b36573b4738073846363726072753286b1867154715371754187b0b670b37032707640734071407130 box20987_0_gram32_run0_eq (box20987_0_gram32_run32_eq)

def box20987_0_gram32 : Tree 12 := .close 64 0x65a8a58785a6a7656574a764a573857365436372a762753287b186b15371b6705470327076406340b140a7b8a486735471547054605287b186b1b68184b0b670b470547075406140b1305410a3b8b17565746174507480b36573b4738073846363726072753286b1867154715371754187b0b670b37032707640734071407130
private theorem box20987_0_gram32_checked : box20987_0_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram32_run (by decide +kernel)

private def box20987_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram31_right.bind (run row20987Orientation.signs 32 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364817387b13270b16076407140b130b387a48673648463a062703287b186b187b0b670327076407340634071406140b1307130213060727032b370327076407340))).map Grid.toRows)
private def box20987_0_gram33_run0 : Option (Grid 12) := box20987_0_gram33_run0Rows.map Grid.ofRows
private theorem box20987_0_gram33_run0_eq : (box20987_0_gram31_right.bind (run row20987Orientation.signs 32 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364817387b13270b16076407140b130b387a48673648463a062703287b186b187b0b670327076407340634071406140b1307130213060727032b370327076407340)) = box20987_0_gram33_run0 := by decide +kernel

private def box20987_0_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram33_run0.bind (run row20987Orientation.signs 32 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364))).map Grid.toRows)
private def box20987_0_gram33_run32 : Option (Grid 12) := box20987_0_gram33_run32Rows.map Grid.ofRows
private theorem box20987_0_gram33_run32_eq : (box20987_0_gram33_run0.bind (run row20987Orientation.signs 32 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364)) = box20987_0_gram33_run32 := by decide +kernel

private def box20987_0_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram33_run32.bind (run row20987Orientation.signs 14 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084))).map Grid.toRows)
private def box20987_0_gram33_run64 : Option (Grid 12) := box20987_0_gram33_run64Rows.map Grid.ofRows
private theorem box20987_0_gram33_run64_eq : (box20987_0_gram33_run32.bind (run row20987Orientation.signs 14 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084)) = box20987_0_gram33_run64 := by decide +kernel

private theorem box20987_0_gram33_run : box20987_0_gram31_right.bind (run row20987Orientation.signs 78 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364817387b13270b16076407140b130b387a48673648463a062703287b186b187b0b670327076407340634071406140b1307130213060727032b370327076407340) = box20987_0_gram33_run64 :=
  run_from_eq row20987Orientation.signs 32 46 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364817387b13270b16076407140b130b387a48673648463a062703287b186b187b0b670327076407340634071406140b1307130213060727032b370327076407340 box20987_0_gram33_run0_eq (run_from_eq row20987Orientation.signs 32 14 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364 box20987_0_gram33_run32_eq (box20987_0_gram33_run64_eq))

def box20987_0_gram33 : Tree 12 := .close 78 0xa076a075a574a783a073a76387b154715021a460b160a386a375a084a7647364a783a0838673a573817387b1b681b670a460764071408430b130b387a486a386a375a764a783a0838673817380737532703287b1b130b387a3647364817387b13270b16076407140b130b387a48673648463a062703287b186b187b0b670327076407340634071406140b1307130213060727032b370327076407340
private theorem box20987_0_gram33_checked : box20987_0_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box20987_0_gram33_run (by decide +kernel)

def box20987_0_gram31 : Tree 12 := .split 5 0xb130b672b370b270b340 0 7 (112162944191957) box20987_0_gram32 box20987_0_gram33
private theorem box20987_0_gram31_checked : box20987_0_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box20987_0_gram31_run box20987_0_gram31_left_eq box20987_0_gram31_right_eq box20987_0_gram32_checked box20987_0_gram33_checked

private def box20987_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram30_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
private def box20987_0_gram34_run0 : Option (Grid 12) := box20987_0_gram34_run0Rows.map Grid.ofRows
private theorem box20987_0_gram34_run0_eq : (box20987_0_gram30_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_0_gram34_run0 := by decide +kernel

private theorem box20987_0_gram34_run : box20987_0_gram30_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_0_gram34_run0 :=
  box20987_0_gram34_run0_eq

private def box20987_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram34_run0 0 0 0 7 (112162944191957) false).map Grid.toRows)
private def box20987_0_gram34_left : Option (Grid 12) := box20987_0_gram34_leftRows.map Grid.ofRows
private theorem box20987_0_gram34_left_eq : splitChild? row20987Orientation.signs box20987_0_gram34_run0 0 0 0 7 (112162944191957) false = box20987_0_gram34_left := by decide +kernel

private def box20987_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram34_run0 0 0 0 7 (112162944191957) true).map Grid.toRows)
private def box20987_0_gram34_right : Option (Grid 12) := box20987_0_gram34_rightRows.map Grid.ofRows
private theorem box20987_0_gram34_right_eq : splitChild? row20987Orientation.signs box20987_0_gram34_run0 0 0 0 7 (112162944191957) true = box20987_0_gram34_right := by decide +kernel

private def box20987_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram34_left.bind (run row20987Orientation.signs 19 0xb073b387735487b154707540b1305410b175507487b3753254715371b3703270734071407130))).map Grid.toRows)
private def box20987_0_gram35_run0 : Option (Grid 12) := box20987_0_gram35_run0Rows.map Grid.ofRows
private theorem box20987_0_gram35_run0_eq : (box20987_0_gram34_left.bind (run row20987Orientation.signs 19 0xb073b387735487b154707540b1305410b175507487b3753254715371b3703270734071407130)) = box20987_0_gram35_run0 := by decide +kernel

private theorem box20987_0_gram35_run : box20987_0_gram34_left.bind (run row20987Orientation.signs 19 0xb073b387735487b154707540b1305410b175507487b3753254715371b3703270734071407130) = box20987_0_gram35_run0 :=
  box20987_0_gram35_run0_eq

def box20987_0_gram35 : Tree 12 := .close 19 0xb073b387735487b154707540b1305410b175507487b3753254715371b3703270734071407130
private theorem box20987_0_gram35_checked : box20987_0_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram35_run (by decide +kernel)

private def box20987_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram34_right.bind (run row20987Orientation.signs 32 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640714021303210a486b175736421738463a0627532703286b1b6818061b670327076407340634071406140b13071302130b67260727032b370b270327076407340))).map Grid.toRows)
private def box20987_0_gram36_run0 : Option (Grid 12) := box20987_0_gram36_run0Rows.map Grid.ofRows
private theorem box20987_0_gram36_run0_eq : (box20987_0_gram34_right.bind (run row20987Orientation.signs 32 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640714021303210a486b175736421738463a0627532703286b1b6818061b670327076407340634071406140b13071302130b67260727032b370b270327076407340)) = box20987_0_gram36_run0 := by decide +kernel

private def box20987_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram36_run0.bind (run row20987Orientation.signs 32 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640))).map Grid.toRows)
private def box20987_0_gram36_run32 : Option (Grid 12) := box20987_0_gram36_run32Rows.map Grid.ofRows
private theorem box20987_0_gram36_run32_eq : (box20987_0_gram36_run0.bind (run row20987Orientation.signs 32 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640)) = box20987_0_gram36_run32 := by decide +kernel

private def box20987_0_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram36_run32.bind (run row20987Orientation.signs 25 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a08381732173))).map Grid.toRows)
private def box20987_0_gram36_run64 : Option (Grid 12) := box20987_0_gram36_run64Rows.map Grid.ofRows
private theorem box20987_0_gram36_run64_eq : (box20987_0_gram36_run32.bind (run row20987Orientation.signs 25 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a08381732173)) = box20987_0_gram36_run64 := by decide +kernel

private theorem box20987_0_gram36_run : box20987_0_gram34_right.bind (run row20987Orientation.signs 89 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640714021303210a486b175736421738463a0627532703286b1b6818061b670327076407340634071406140b13071302130b67260727032b370b270327076407340) = box20987_0_gram36_run64 :=
  run_from_eq row20987Orientation.signs 32 57 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640714021303210a486b175736421738463a0627532703286b1b6818061b670327076407340634071406140b13071302130b67260727032b370b270327076407340 box20987_0_gram36_run0_eq (run_from_eq row20987Orientation.signs 32 25 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640 box20987_0_gram36_run32_eq (box20987_0_gram36_run64_eq))

def box20987_0_gram36 : Tree 12 := .close 89 0xa376a785a375a764a783a5738573753287b1a460b1607640b130321085b9b387a486a386a375a7647364a783a0838173217380737532703287b186b1b681b571b670b370b16076407140b1302130321080b7b387a386a364736481732173703287b186b1b68187b0b670b3703270b1607640714021303210a486b175736421738463a0627532703286b1b6818061b670327076407340634071406140b13071302130b67260727032b370b270327076407340
private theorem box20987_0_gram36_checked : box20987_0_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box20987_0_gram36_run (by decide +kernel)

def box20987_0_gram34 : Tree 12 := .split 1 0xb640 0 7 (112162944191957) box20987_0_gram35 box20987_0_gram36
private theorem box20987_0_gram34_checked : box20987_0_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram34_run box20987_0_gram34_left_eq box20987_0_gram34_right_eq box20987_0_gram35_checked box20987_0_gram36_checked

def box20987_0_gram30 : Tree 12 := .split 4 0xb375736480737640 0 11 (168296809185993) box20987_0_gram31 box20987_0_gram34
private theorem box20987_0_gram30_checked : box20987_0_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram30_run box20987_0_gram30_left_eq box20987_0_gram30_right_eq box20987_0_gram31_checked box20987_0_gram34_checked

def box20987_0_gram28 : Tree 12 := .split 1 0xb640 0 7 (89512291284735) box20987_0_gram29 box20987_0_gram30
private theorem box20987_0_gram28_checked : box20987_0_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram28_run box20987_0_gram28_left_eq box20987_0_gram28_right_eq box20987_0_gram29_checked box20987_0_gram30_checked

def box20987_0_gram14 : Tree 12 := .split 4 0x7054541070325021 0 11 (132436299326540) box20987_0_gram15 box20987_0_gram28
theorem box20987_0_gram14_checked : box20987_0_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram14_run box20987_0_gram14_left_eq box20987_0_gram14_right_eq box20987_0_gram15_checked box20987_0_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
