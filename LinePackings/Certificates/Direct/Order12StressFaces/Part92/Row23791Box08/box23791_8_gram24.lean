module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box08.Bounds

/-! # Gram checks for row 23791 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram0_right.bind (run row23791Orientation.signs 6 0x213032102130321021303210))).map Grid.toRows)
private def box23791_8_gram24_run0 : Option (Grid 12) := box23791_8_gram24_run0Rows.map Grid.ofRows
private theorem box23791_8_gram24_run0_eq : (box23791_8_gram0_right.bind (run row23791Orientation.signs 6 0x213032102130321021303210)) = box23791_8_gram24_run0 := by decide +kernel

private theorem box23791_8_gram24_run : box23791_8_gram0_right.bind (run row23791Orientation.signs 6 0x213032102130321021303210) = box23791_8_gram24_run0 :=
  box23791_8_gram24_run0_eq

private def box23791_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram24_run0 0 0 0 7 (164280493534394) false).map Grid.toRows)
private def box23791_8_gram24_left : Option (Grid 12) := box23791_8_gram24_leftRows.map Grid.ofRows
private theorem box23791_8_gram24_left_eq : splitChild? row23791Orientation.signs box23791_8_gram24_run0 0 0 0 7 (164280493534394) false = box23791_8_gram24_left := by decide +kernel

private def box23791_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram24_run0 0 0 0 7 (164280493534394) true).map Grid.toRows)
private def box23791_8_gram24_right : Option (Grid 12) := box23791_8_gram24_rightRows.map Grid.ofRows
private theorem box23791_8_gram24_right_eq : splitChild? row23791Orientation.signs box23791_8_gram24_run0 0 0 0 7 (164280493534394) true = box23791_8_gram24_right := by decide +kernel

private theorem box23791_8_gram25_run : box23791_8_gram24_left.bind (run row23791Orientation.signs 0 0x0) = box23791_8_gram24_left :=
  run_from_zero row23791Orientation.signs 0 box23791_8_gram24_left

private def box23791_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram24_left 0 0 1 2 (83770129715390) false).map Grid.toRows)
private def box23791_8_gram25_left : Option (Grid 12) := box23791_8_gram25_leftRows.map Grid.ofRows
private theorem box23791_8_gram25_left_eq : splitChild? row23791Orientation.signs box23791_8_gram24_left 0 0 1 2 (83770129715390) false = box23791_8_gram25_left := by decide +kernel

private def box23791_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram24_left 0 0 1 2 (83770129715390) true).map Grid.toRows)
private def box23791_8_gram25_right : Option (Grid 12) := box23791_8_gram25_rightRows.map Grid.ofRows
private theorem box23791_8_gram25_right_eq : splitChild? row23791Orientation.signs box23791_8_gram24_left 0 0 1 2 (83770129715390) true = box23791_8_gram25_right := by decide +kernel

private def box23791_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram25_left.bind (run row23791Orientation.signs 25 0xb184813264818261842181328261216032106152605281325021216032106052826150212160605281325021612042103210))).map Grid.toRows)
private def box23791_8_gram26_run0 : Option (Grid 12) := box23791_8_gram26_run0Rows.map Grid.ofRows
private theorem box23791_8_gram26_run0_eq : (box23791_8_gram25_left.bind (run row23791Orientation.signs 25 0xb184813264818261842181328261216032106152605281325021216032106052826150212160605281325021612042103210)) = box23791_8_gram26_run0 := by decide +kernel

private theorem box23791_8_gram26_run : box23791_8_gram25_left.bind (run row23791Orientation.signs 25 0xb184813264818261842181328261216032106152605281325021216032106052826150212160605281325021612042103210) = box23791_8_gram26_run0 :=
  box23791_8_gram26_run0_eq

private def box23791_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram26_run0 0 0 0 7 (142864337151137) false).map Grid.toRows)
private def box23791_8_gram26_left : Option (Grid 12) := box23791_8_gram26_leftRows.map Grid.ofRows
private theorem box23791_8_gram26_left_eq : splitChild? row23791Orientation.signs box23791_8_gram26_run0 0 0 0 7 (142864337151137) false = box23791_8_gram26_left := by decide +kernel

private def box23791_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram26_run0 0 0 0 7 (142864337151137) true).map Grid.toRows)
private def box23791_8_gram26_right : Option (Grid 12) := box23791_8_gram26_rightRows.map Grid.ofRows
private theorem box23791_8_gram26_right_eq : splitChild? row23791Orientation.signs box23791_8_gram26_run0 0 0 0 7 (142864337151137) true = box23791_8_gram26_right := by decide +kernel

private def box23791_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram26_left.bind (run row23791Orientation.signs 3 0xb28787617120))).map Grid.toRows)
private def box23791_8_gram27_run0 : Option (Grid 12) := box23791_8_gram27_run0Rows.map Grid.ofRows
private theorem box23791_8_gram27_run0_eq : (box23791_8_gram26_left.bind (run row23791Orientation.signs 3 0xb28787617120)) = box23791_8_gram27_run0 := by decide +kernel

private theorem box23791_8_gram27_run : box23791_8_gram26_left.bind (run row23791Orientation.signs 3 0xb28787617120) = box23791_8_gram27_run0 :=
  box23791_8_gram27_run0_eq

private def box23791_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram27_run0 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23791_8_gram27_left : Option (Grid 12) := box23791_8_gram27_leftRows.map Grid.ofRows
private theorem box23791_8_gram27_left_eq : splitChild? row23791Orientation.signs box23791_8_gram27_run0 0 0 1 2 (70422247599544) false = box23791_8_gram27_left := by decide +kernel

private def box23791_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram27_run0 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23791_8_gram27_right : Option (Grid 12) := box23791_8_gram27_rightRows.map Grid.ofRows
private theorem box23791_8_gram27_right_eq : splitChild? row23791Orientation.signs box23791_8_gram27_run0 0 0 1 2 (70422247599544) true = box23791_8_gram27_right := by decide +kernel

private def box23791_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram27_left.bind (run row23791Orientation.signs 25 0x71b4b18484b2b182826184217460716021607620641042b7b273b38260528132b27182617351325173215021712061204210))).map Grid.toRows)
private def box23791_8_gram28_run0 : Option (Grid 12) := box23791_8_gram28_run0Rows.map Grid.ofRows
private theorem box23791_8_gram28_run0_eq : (box23791_8_gram27_left.bind (run row23791Orientation.signs 25 0x71b4b18484b2b182826184217460716021607620641042b7b273b38260528132b27182617351325173215021712061204210)) = box23791_8_gram28_run0 := by decide +kernel

private theorem box23791_8_gram28_run : box23791_8_gram27_left.bind (run row23791Orientation.signs 25 0x71b4b18484b2b182826184217460716021607620641042b7b273b38260528132b27182617351325173215021712061204210) = box23791_8_gram28_run0 :=
  box23791_8_gram28_run0_eq

def box23791_8_gram28 : Tree 12 := .close 25 0x71b4b18484b2b182826184217460716021607620641042b7b273b38260528132b27182617351325173215021712061204210
private theorem box23791_8_gram28_checked : box23791_8_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram28_run (by decide +kernel)

private def box23791_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram27_right.bind (run row23791Orientation.signs 32 0x217071b4b18484b2b18284b14281745171b4b273b382b182548182617451b273b3828532813254818261746076206410b28761528732853275328132826187217321732071203210))).map Grid.toRows)
private def box23791_8_gram29_run0 : Option (Grid 12) := box23791_8_gram29_run0Rows.map Grid.ofRows
private theorem box23791_8_gram29_run0_eq : (box23791_8_gram27_right.bind (run row23791Orientation.signs 32 0x217071b4b18484b2b18284b14281745171b4b273b382b182548182617451b273b3828532813254818261746076206410b28761528732853275328132826187217321732071203210)) = box23791_8_gram29_run0 := by decide +kernel

private def box23791_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram29_run0.bind (run row23791Orientation.signs 4 0x217071b4b18484b2))).map Grid.toRows)
private def box23791_8_gram29_run32 : Option (Grid 12) := box23791_8_gram29_run32Rows.map Grid.ofRows
private theorem box23791_8_gram29_run32_eq : (box23791_8_gram29_run0.bind (run row23791Orientation.signs 4 0x217071b4b18484b2)) = box23791_8_gram29_run32 := by decide +kernel

private theorem box23791_8_gram29_run : box23791_8_gram27_right.bind (run row23791Orientation.signs 36 0x217071b4b18484b2b18284b14281745171b4b273b382b182548182617451b273b3828532813254818261746076206410b28761528732853275328132826187217321732071203210) = box23791_8_gram29_run32 :=
  run_from_eq row23791Orientation.signs 32 4 0x217071b4b18484b2b18284b14281745171b4b273b382b182548182617451b273b3828532813254818261746076206410b28761528732853275328132826187217321732071203210 box23791_8_gram29_run0_eq (box23791_8_gram29_run32_eq)

def box23791_8_gram29 : Tree 12 := .close 36 0x217071b4b18484b2b18284b14281745171b4b273b382b182548182617451b273b3828532813254818261746076206410b28761528732853275328132826187217321732071203210
private theorem box23791_8_gram29_checked : box23791_8_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram29_run (by decide +kernel)

def box23791_8_gram27 : Tree 12 := .split 3 0xb28787617120 1 2 (70422247599544) box23791_8_gram28 box23791_8_gram29
private theorem box23791_8_gram27_checked : box23791_8_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram27_run box23791_8_gram27_left_eq box23791_8_gram27_right_eq box23791_8_gram28_checked box23791_8_gram29_checked

private def box23791_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram26_right.bind (run row23791Orientation.signs 3 0xb287b382b581))).map Grid.toRows)
private def box23791_8_gram30_run0 : Option (Grid 12) := box23791_8_gram30_run0Rows.map Grid.ofRows
private theorem box23791_8_gram30_run0_eq : (box23791_8_gram26_right.bind (run row23791Orientation.signs 3 0xb287b382b581)) = box23791_8_gram30_run0 := by decide +kernel

private theorem box23791_8_gram30_run : box23791_8_gram26_right.bind (run row23791Orientation.signs 3 0xb287b382b581) = box23791_8_gram30_run0 :=
  box23791_8_gram30_run0_eq

private def box23791_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram30_run0 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23791_8_gram30_left : Option (Grid 12) := box23791_8_gram30_leftRows.map Grid.ofRows
private theorem box23791_8_gram30_left_eq : splitChild? row23791Orientation.signs box23791_8_gram30_run0 0 0 1 2 (70422247599544) false = box23791_8_gram30_left := by decide +kernel

private def box23791_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram30_run0 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23791_8_gram30_right : Option (Grid 12) := box23791_8_gram30_rightRows.map Grid.ofRows
private theorem box23791_8_gram30_right_eq : splitChild? row23791Orientation.signs box23791_8_gram30_run0 0 0 1 2 (70422247599544) true = box23791_8_gram30_right := by decide +kernel

private def box23791_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram30_left.bind (run row23791Orientation.signs 32 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b27187617461826192317621642173215321432180217160216076207320631042b7918671b4b1849283b573b2739863b3824382b18263526052b53284328132b2717461826180617351325176216421732153215021712061204210))).map Grid.toRows)
private def box23791_8_gram31_run0 : Option (Grid 12) := box23791_8_gram31_run0Rows.map Grid.ofRows
private theorem box23791_8_gram31_run0_eq : (box23791_8_gram30_left.bind (run row23791Orientation.signs 32 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b27187617461826192317621642173215321432180217160216076207320631042b7918671b4b1849283b573b2739863b3824382b18263526052b53284328132b2717461826180617351325176216421732153215021712061204210)) = box23791_8_gram31_run0 := by decide +kernel

private def box23791_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram31_run0.bind (run row23791Orientation.signs 30 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b2718761746182619231762164217321532143218021716021607620))).map Grid.toRows)
private def box23791_8_gram31_run32 : Option (Grid 12) := box23791_8_gram31_run32Rows.map Grid.ofRows
private theorem box23791_8_gram31_run32_eq : (box23791_8_gram31_run0.bind (run row23791Orientation.signs 30 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b2718761746182619231762164217321532143218021716021607620)) = box23791_8_gram31_run32 := by decide +kernel

private theorem box23791_8_gram31_run : box23791_8_gram30_left.bind (run row23791Orientation.signs 62 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b27187617461826192317621642173215321432180217160216076207320631042b7918671b4b1849283b573b2739863b3824382b18263526052b53284328132b2717461826180617351325176216421732153215021712061204210) = box23791_8_gram31_run32 :=
  run_from_eq row23791Orientation.signs 32 30 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b27187617461826192317621642173215321432180217160216076207320631042b7918671b4b1849283b573b2739863b3824382b18263526052b53284328132b2717461826180617351325176216421732153215021712061204210 box23791_8_gram31_run0_eq (box23791_8_gram31_run32_eq)

def box23791_8_gram31 : Tree 12 := .close 62 0x409894a797a474b3978390839863945387b284b243b2b382956254b142b1b281b27187617461826192317621642173215321432180217160216076207320631042b7918671b4b1849283b573b2739863b3824382b18263526052b53284328132b2717461826180617351325176216421732153215021712061204210
private theorem box23791_8_gram31_checked : box23791_8_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram31_run (by decide +kernel)

private def box23791_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram30_right.bind (run row23791Orientation.signs 32 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b27387b284b243b2b382b1829162853281324381826192317460641042b79186b2739863b38263526152605275328132b27182617621732153215021732071203210))).map Grid.toRows)
private def box23791_8_gram32_run0 : Option (Grid 12) := box23791_8_gram32_run0Rows.map Grid.ofRows
private theorem box23791_8_gram32_run0_eq : (box23791_8_gram30_right.bind (run row23791Orientation.signs 32 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b27387b284b243b2b382b1829162853281324381826192317460641042b79186b2739863b38263526152605275328132b27182617621732153215021732071203210)) = box23791_8_gram32_run0 := by decide +kernel

private def box23791_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram32_run0.bind (run row23791Orientation.signs 32 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b273))).map Grid.toRows)
private def box23791_8_gram32_run32 : Option (Grid 12) := box23791_8_gram32_run32Rows.map Grid.ofRows
private theorem box23791_8_gram32_run32_eq : (box23791_8_gram32_run0.bind (run row23791Orientation.signs 32 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b273)) = box23791_8_gram32_run32 := by decide +kernel

private theorem box23791_8_gram32_run : box23791_8_gram30_right.bind (run row23791Orientation.signs 64 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b27387b284b243b2b382b1829162853281324381826192317460641042b79186b2739863b38263526152605275328132b27182617621732153215021732071203210) = box23791_8_gram32_run32 :=
  run_from_eq row23791Orientation.signs 32 32 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b27387b284b243b2b382b1829162853281324381826192317460641042b79186b2739863b38263526152605275328132b27182617621732153215021732071203210 box23791_8_gram32_run0_eq (box23791_8_gram32_run32_eq)

def box23791_8_gram32 : Tree 12 := .close 64 0x7541543174a994a771b497a4b1849463975384b243b2b3827382b182956287b174b164b1b6817481648154814281826194319231432142b771b4b1849283b27387b284b243b2b382b1829162853281324381826192317460641042b79186b2739863b38263526152605275328132b27182617621732153215021732071203210
private theorem box23791_8_gram32_checked : box23791_8_gram32.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram32_run (by decide +kernel)

def box23791_8_gram30 : Tree 12 := .split 3 0xb287b382b581 1 2 (70422247599544) box23791_8_gram31 box23791_8_gram32
private theorem box23791_8_gram30_checked : box23791_8_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram30_run box23791_8_gram30_left_eq box23791_8_gram30_right_eq box23791_8_gram31_checked box23791_8_gram32_checked

def box23791_8_gram26 : Tree 12 := .split 25 0xb184813264818261842181328261216032106152605281325021216032106052826150212160605281325021612042103210 0 7 (142864337151137) box23791_8_gram27 box23791_8_gram30
private theorem box23791_8_gram26_checked : box23791_8_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram26_run box23791_8_gram26_left_eq box23791_8_gram26_right_eq box23791_8_gram27_checked box23791_8_gram30_checked

private def box23791_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram25_right.bind (run row23791Orientation.signs 32 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b3826152843281328261425173215021213071203210b273b38261528132548182617321213071203210b28761528732853281328261872173212130712032106152813282612130321061528132213073203210))).map Grid.toRows)
private def box23791_8_gram33_run0 : Option (Grid 12) := box23791_8_gram33_run0Rows.map Grid.ofRows
private theorem box23791_8_gram33_run0_eq : (box23791_8_gram25_right.bind (run row23791Orientation.signs 32 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b3826152843281328261425173215021213071203210b273b38261528132548182617321213071203210b28761528732853281328261872173212130712032106152813282612130321061528132213073203210)) = box23791_8_gram33_run0 := by decide +kernel

private def box23791_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram33_run0.bind (run row23791Orientation.signs 32 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b382615284328132826142517321502121307120))).map Grid.toRows)
private def box23791_8_gram33_run32 : Option (Grid 12) := box23791_8_gram33_run32Rows.map Grid.ofRows
private theorem box23791_8_gram33_run32_eq : (box23791_8_gram33_run0.bind (run row23791Orientation.signs 32 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b382615284328132826142517321502121307120)) = box23791_8_gram33_run32 := by decide +kernel

private def box23791_8_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram33_run32.bind (run row23791Orientation.signs 32 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b154818261))).map Grid.toRows)
private def box23791_8_gram33_run64 : Option (Grid 12) := box23791_8_gram33_run64Rows.map Grid.ofRows
private theorem box23791_8_gram33_run64_eq : (box23791_8_gram33_run32.bind (run row23791Orientation.signs 32 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b154818261)) = box23791_8_gram33_run64 := by decide +kernel

private def box23791_8_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram33_run64.bind (run row23791Orientation.signs 2 0x71b4b184))).map Grid.toRows)
private def box23791_8_gram33_run96 : Option (Grid 12) := box23791_8_gram33_run96Rows.map Grid.ofRows
private theorem box23791_8_gram33_run96_eq : (box23791_8_gram33_run64.bind (run row23791Orientation.signs 2 0x71b4b184)) = box23791_8_gram33_run96 := by decide +kernel

private theorem box23791_8_gram33_run : box23791_8_gram25_right.bind (run row23791Orientation.signs 98 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b3826152843281328261425173215021213071203210b273b38261528132548182617321213071203210b28761528732853281328261872173212130712032106152813282612130321061528132213073203210) = box23791_8_gram33_run96 :=
  run_from_eq row23791Orientation.signs 32 66 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b3826152843281328261425173215021213071203210b273b38261528132548182617321213071203210b28761528732853281328261872173212130712032106152813282612130321061528132213073203210 box23791_8_gram33_run0_eq (run_from_eq row23791Orientation.signs 32 34 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b382615284328132826142517321502121307120 box23791_8_gram33_run32_eq (run_from_eq row23791Orientation.signs 32 2 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b154818261 box23791_8_gram33_run64_eq (box23791_8_gram33_run96_eq)))

private def box23791_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram33_run96 0 0 0 7 (142864337151137) false).map Grid.toRows)
private def box23791_8_gram33_left : Option (Grid 12) := box23791_8_gram33_leftRows.map Grid.ofRows
private theorem box23791_8_gram33_left_eq : splitChild? row23791Orientation.signs box23791_8_gram33_run96 0 0 0 7 (142864337151137) false = box23791_8_gram33_left := by decide +kernel

private def box23791_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram33_run96 0 0 0 7 (142864337151137) true).map Grid.toRows)
private def box23791_8_gram33_right : Option (Grid 12) := box23791_8_gram33_rightRows.map Grid.ofRows
private theorem box23791_8_gram33_right_eq : splitChild? row23791Orientation.signs box23791_8_gram33_run96 0 0 0 7 (142864337151137) true = box23791_8_gram33_right := by decide +kernel

private def box23791_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram33_left.bind (run row23791Orientation.signs 8 0x74a994a797a497537481946073207120))).map Grid.toRows)
private def box23791_8_gram34_run0 : Option (Grid 12) := box23791_8_gram34_run0Rows.map Grid.ofRows
private theorem box23791_8_gram34_run0_eq : (box23791_8_gram33_left.bind (run row23791Orientation.signs 8 0x74a994a797a497537481946073207120)) = box23791_8_gram34_run0 := by decide +kernel

private theorem box23791_8_gram34_run : box23791_8_gram33_left.bind (run row23791Orientation.signs 8 0x74a994a797a497537481946073207120) = box23791_8_gram34_run0 :=
  box23791_8_gram34_run0_eq

def box23791_8_gram34 : Tree 12 := .close 8 0x74a994a797a497537481946073207120
private theorem box23791_8_gram34_checked : box23791_8_gram34.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram34_run (by decide +kernel)

private def box23791_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram33_right.bind (run row23791Orientation.signs 20 0x6421647042707460764074a994a797a4975375327481648142818761406176217321649094607120))).map Grid.toRows)
private def box23791_8_gram35_run0 : Option (Grid 12) := box23791_8_gram35_run0Rows.map Grid.ofRows
private theorem box23791_8_gram35_run0_eq : (box23791_8_gram33_right.bind (run row23791Orientation.signs 20 0x6421647042707460764074a994a797a4975375327481648142818761406176217321649094607120)) = box23791_8_gram35_run0 := by decide +kernel

private theorem box23791_8_gram35_run : box23791_8_gram33_right.bind (run row23791Orientation.signs 20 0x6421647042707460764074a994a797a4975375327481648142818761406176217321649094607120) = box23791_8_gram35_run0 :=
  box23791_8_gram35_run0_eq

def box23791_8_gram35 : Tree 12 := .close 20 0x6421647042707460764074a994a797a4975375327481648142818761406176217321649094607120
private theorem box23791_8_gram35_checked : box23791_8_gram35.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram35_run (by decide +kernel)

def box23791_8_gram33 : Tree 12 := .split 98 0x71b4b18484b2b18287b17481648142814061649074809460b184b27384b2b38264814281b27384b2b38284b1428182614251b184b273b382b1828132803284b1548182617321532121303210b184b273b382b182615260528532732121307120b273b3823210b273b38281328261b273b3826152843281328261425173215021213071203210b273b38261528132548182617321213071203210b28761528732853281328261872173212130712032106152813282612130321061528132213073203210 0 7 (142864337151137) box23791_8_gram34 box23791_8_gram35
private theorem box23791_8_gram33_checked : box23791_8_gram33.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram33_run box23791_8_gram33_left_eq box23791_8_gram33_right_eq box23791_8_gram34_checked box23791_8_gram35_checked

def box23791_8_gram25 : Tree 12 := .split 0 0x0 1 2 (83770129715390) box23791_8_gram26 box23791_8_gram33
private theorem box23791_8_gram25_checked : box23791_8_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram25_run box23791_8_gram25_left_eq box23791_8_gram25_right_eq box23791_8_gram26_checked box23791_8_gram33_checked

private theorem box23791_8_gram36_run : box23791_8_gram24_right.bind (run row23791Orientation.signs 0 0x0) = box23791_8_gram24_right :=
  run_from_zero row23791Orientation.signs 0 box23791_8_gram24_right

private def box23791_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram24_right 0 0 1 2 (83770129715390) false).map Grid.toRows)
private def box23791_8_gram36_left : Option (Grid 12) := box23791_8_gram36_leftRows.map Grid.ofRows
private theorem box23791_8_gram36_left_eq : splitChild? row23791Orientation.signs box23791_8_gram24_right 0 0 1 2 (83770129715390) false = box23791_8_gram36_left := by decide +kernel

private def box23791_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram24_right 0 0 1 2 (83770129715390) true).map Grid.toRows)
private def box23791_8_gram36_right : Option (Grid 12) := box23791_8_gram36_rightRows.map Grid.ofRows
private theorem box23791_8_gram36_right_eq : splitChild? row23791Orientation.signs box23791_8_gram24_right 0 0 1 2 (83770129715390) true = box23791_8_gram36_right := by decide +kernel

private def box23791_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram36_left.bind (run row23791Orientation.signs 32 0xb2878132826181328261b1846152605281328261762184215321502121603210615260528132826150212160321060525021216060528132826150217120612042103210))).map Grid.toRows)
private def box23791_8_gram37_run0 : Option (Grid 12) := box23791_8_gram37_run0Rows.map Grid.ofRows
private theorem box23791_8_gram37_run0_eq : (box23791_8_gram36_left.bind (run row23791Orientation.signs 32 0xb2878132826181328261b1846152605281328261762184215321502121603210615260528132826150212160321060525021216060528132826150217120612042103210)) = box23791_8_gram37_run0 := by decide +kernel

private def box23791_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram37_run0.bind (run row23791Orientation.signs 2 0xb2878132))).map Grid.toRows)
private def box23791_8_gram37_run32 : Option (Grid 12) := box23791_8_gram37_run32Rows.map Grid.ofRows
private theorem box23791_8_gram37_run32_eq : (box23791_8_gram37_run0.bind (run row23791Orientation.signs 2 0xb2878132)) = box23791_8_gram37_run32 := by decide +kernel

private theorem box23791_8_gram37_run : box23791_8_gram36_left.bind (run row23791Orientation.signs 34 0xb2878132826181328261b1846152605281328261762184215321502121603210615260528132826150212160321060525021216060528132826150217120612042103210) = box23791_8_gram37_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0xb2878132826181328261b1846152605281328261762184215321502121603210615260528132826150212160321060525021216060528132826150217120612042103210 box23791_8_gram37_run0_eq (box23791_8_gram37_run32_eq)

private def box23791_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram37_run32 0 0 0 7 (185696649917651) false).map Grid.toRows)
private def box23791_8_gram37_left : Option (Grid 12) := box23791_8_gram37_leftRows.map Grid.ofRows
private theorem box23791_8_gram37_left_eq : splitChild? row23791Orientation.signs box23791_8_gram37_run32 0 0 0 7 (185696649917651) false = box23791_8_gram37_left := by decide +kernel

private def box23791_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram37_run32 0 0 0 7 (185696649917651) true).map Grid.toRows)
private def box23791_8_gram37_right : Option (Grid 12) := box23791_8_gram37_rightRows.map Grid.ofRows
private theorem box23791_8_gram37_right_eq : splitChild? row23791Orientation.signs box23791_8_gram37_run32 0 0 0 7 (185696649917651) true = box23791_8_gram37_right := by decide +kernel

private def box23791_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram37_left.bind (run row23791Orientation.signs 11 0x42b7b184b18284b1b271b182b2717621716076217160))).map Grid.toRows)
private def box23791_8_gram38_run0 : Option (Grid 12) := box23791_8_gram38_run0Rows.map Grid.ofRows
private theorem box23791_8_gram38_run0_eq : (box23791_8_gram37_left.bind (run row23791Orientation.signs 11 0x42b7b184b18284b1b271b182b2717621716076217160)) = box23791_8_gram38_run0 := by decide +kernel

private theorem box23791_8_gram38_run : box23791_8_gram37_left.bind (run row23791Orientation.signs 11 0x42b7b184b18284b1b271b182b2717621716076217160) = box23791_8_gram38_run0 :=
  box23791_8_gram38_run0_eq

private def box23791_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram38_run0 0 0 1 2 (70422247599544) false).map Grid.toRows)
private def box23791_8_gram38_left : Option (Grid 12) := box23791_8_gram38_leftRows.map Grid.ofRows
private theorem box23791_8_gram38_left_eq : splitChild? row23791Orientation.signs box23791_8_gram38_run0 0 0 1 2 (70422247599544) false = box23791_8_gram38_left := by decide +kernel

private def box23791_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram38_run0 0 0 1 2 (70422247599544) true).map Grid.toRows)
private def box23791_8_gram38_right : Option (Grid 12) := box23791_8_gram38_rightRows.map Grid.ofRows
private theorem box23791_8_gram38_right_eq : splitChild? row23791Orientation.signs box23791_8_gram38_run0 0 0 1 2 (70422247599544) true = box23791_8_gram38_right := by decide +kernel

private def box23791_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram38_left.bind (run row23791Orientation.signs 27 0xb072b281b271826171602160b087b18487b284b2b182b08280526052853284328132b271876182613251762150217160712061204210))).map Grid.toRows)
private def box23791_8_gram39_run0 : Option (Grid 12) := box23791_8_gram39_run0Rows.map Grid.ofRows
private theorem box23791_8_gram39_run0_eq : (box23791_8_gram38_left.bind (run row23791Orientation.signs 27 0xb072b281b271826171602160b087b18487b284b2b182b08280526052853284328132b271876182613251762150217160712061204210)) = box23791_8_gram39_run0 := by decide +kernel

private theorem box23791_8_gram39_run : box23791_8_gram38_left.bind (run row23791Orientation.signs 27 0xb072b281b271826171602160b087b18487b284b2b182b08280526052853284328132b271876182613251762150217160712061204210) = box23791_8_gram39_run0 :=
  box23791_8_gram39_run0_eq

def box23791_8_gram39 : Tree 12 := .close 27 0xb072b281b271826171602160b087b18487b284b2b182b08280526052853284328132b271876182613251762150217160712061204210
private theorem box23791_8_gram39_checked : box23791_8_gram39.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram39_run (by decide +kernel)

private def box23791_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram38_right.bind (run row23791Orientation.signs 32 0x218682b3b273b3827382b372b281732171b4b184b27387b284b2b3827382b1828132748142818261b27387b284b2b3828132826142b7b273b38261528132b2718261732171203210))).map Grid.toRows)
private def box23791_8_gram40_run0 : Option (Grid 12) := box23791_8_gram40_run0Rows.map Grid.ofRows
private theorem box23791_8_gram40_run0_eq : (box23791_8_gram38_right.bind (run row23791Orientation.signs 32 0x218682b3b273b3827382b372b281732171b4b184b27387b284b2b3827382b1828132748142818261b27387b284b2b3828132826142b7b273b38261528132b2718261732171203210)) = box23791_8_gram40_run0 := by decide +kernel

private def box23791_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram40_run0.bind (run row23791Orientation.signs 4 0x218682b3b273b382))).map Grid.toRows)
private def box23791_8_gram40_run32 : Option (Grid 12) := box23791_8_gram40_run32Rows.map Grid.ofRows
private theorem box23791_8_gram40_run32_eq : (box23791_8_gram40_run0.bind (run row23791Orientation.signs 4 0x218682b3b273b382)) = box23791_8_gram40_run32 := by decide +kernel

private theorem box23791_8_gram40_run : box23791_8_gram38_right.bind (run row23791Orientation.signs 36 0x218682b3b273b3827382b372b281732171b4b184b27387b284b2b3827382b1828132748142818261b27387b284b2b3828132826142b7b273b38261528132b2718261732171203210) = box23791_8_gram40_run32 :=
  run_from_eq row23791Orientation.signs 32 4 0x218682b3b273b3827382b372b281732171b4b184b27387b284b2b3827382b1828132748142818261b27387b284b2b3828132826142b7b273b38261528132b2718261732171203210 box23791_8_gram40_run0_eq (box23791_8_gram40_run32_eq)

def box23791_8_gram40 : Tree 12 := .close 36 0x218682b3b273b3827382b372b281732171b4b184b27387b284b2b3827382b1828132748142818261b27387b284b2b3828132826142b7b273b38261528132b2718261732171203210
private theorem box23791_8_gram40_checked : box23791_8_gram40.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram40_run (by decide +kernel)

def box23791_8_gram38 : Tree 12 := .split 11 0x42b7b184b18284b1b271b182b2717621716076217160 1 2 (70422247599544) box23791_8_gram39 box23791_8_gram40
private theorem box23791_8_gram38_checked : box23791_8_gram38.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram38_run box23791_8_gram38_left_eq box23791_8_gram38_right_eq box23791_8_gram39_checked box23791_8_gram40_checked

private def box23791_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram37_right.bind (run row23791Orientation.signs 32 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7b1876175b18487b2753284328132b271876176217321716082b7b1876175b18487b2753284328132b27187618261762173217160617575327621716076207320))).map Grid.toRows)
private def box23791_8_gram41_run0 : Option (Grid 12) := box23791_8_gram41_run0Rows.map Grid.ofRows
private theorem box23791_8_gram41_run0_eq : (box23791_8_gram37_right.bind (run row23791Orientation.signs 32 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7b1876175b18487b2753284328132b271876176217321716082b7b1876175b18487b2753284328132b27187618261762173217160617575327621716076207320)) = box23791_8_gram41_run0 := by decide +kernel

private def box23791_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram41_run0.bind (run row23791Orientation.signs 32 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7))).map Grid.toRows)
private def box23791_8_gram41_run32 : Option (Grid 12) := box23791_8_gram41_run32Rows.map Grid.ofRows
private theorem box23791_8_gram41_run32_eq : (box23791_8_gram41_run0.bind (run row23791Orientation.signs 32 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7)) = box23791_8_gram41_run32 := by decide +kernel

private def box23791_8_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram41_run32.bind (run row23791Orientation.signs 12 0xb382b372b281b12082b7b28787b27382b0728132872182b7))).map Grid.toRows)
private def box23791_8_gram41_run64 : Option (Grid 12) := box23791_8_gram41_run64Rows.map Grid.ofRows
private theorem box23791_8_gram41_run64_eq : (box23791_8_gram41_run32.bind (run row23791Orientation.signs 12 0xb382b372b281b12082b7b28787b27382b0728132872182b7)) = box23791_8_gram41_run64 := by decide +kernel

private theorem box23791_8_gram41_run : box23791_8_gram37_right.bind (run row23791Orientation.signs 76 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7b1876175b18487b2753284328132b271876176217321716082b7b1876175b18487b2753284328132b27187618261762173217160617575327621716076207320) = box23791_8_gram41_run64 :=
  run_from_eq row23791Orientation.signs 32 44 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7b1876175b18487b2753284328132b271876176217321716082b7b1876175b18487b2753284328132b27187618261762173217160617575327621716076207320 box23791_8_gram41_run0_eq (run_from_eq row23791Orientation.signs 32 12 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7 box23791_8_gram41_run32_eq (box23791_8_gram41_run64_eq))

def box23791_8_gram41 : Tree 12 := .close 76 0xb382b372b281b12082b7b28787b27382b0728132872182b7b28787b28132872182b7b28787b28132b2718721716082b7b184b182813284b1b271872176217321716082b76175b184b182813284b1b27187617621716082b7b1876175b18487b2753284328132b271876176217321716082b7b1876175b18487b2753284328132b27187618261762173217160617575327621716076207320
private theorem box23791_8_gram41_checked : box23791_8_gram41.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram41_run (by decide +kernel)

def box23791_8_gram37 : Tree 12 := .split 34 0xb2878132826181328261b1846152605281328261762184215321502121603210615260528132826150212160321060525021216060528132826150217120612042103210 0 7 (185696649917651) box23791_8_gram38 box23791_8_gram41
private theorem box23791_8_gram37_checked : box23791_8_gram37.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box23791_8_gram37_run box23791_8_gram37_left_eq box23791_8_gram37_right_eq box23791_8_gram38_checked box23791_8_gram41_checked

private def box23791_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram36_right.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b2739863b382635261528132826173215321213071203210b273b38281328261813273219160213071203210b2876152605287328721732150212130732071203210))).map Grid.toRows)
private def box23791_8_gram42_run0 : Option (Grid 12) := box23791_8_gram42_run0Rows.map Grid.ofRows
private theorem box23791_8_gram42_run0_eq : (box23791_8_gram36_right.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b2739863b382635261528132826173215321213071203210b273b38281328261813273219160213071203210b2876152605287328721732150212130732071203210)) = box23791_8_gram42_run0 := by decide +kernel

private def box23791_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram42_run0.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b273))).map Grid.toRows)
private def box23791_8_gram42_run32 : Option (Grid 12) := box23791_8_gram42_run32Rows.map Grid.ofRows
private theorem box23791_8_gram42_run32_eq : (box23791_8_gram42_run0.bind (run row23791Orientation.signs 32 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b273)) = box23791_8_gram42_run32 := by decide +kernel

private def box23791_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram42_run32.bind (run row23791Orientation.signs 30 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863))).map Grid.toRows)
private def box23791_8_gram42_run64 : Option (Grid 12) := box23791_8_gram42_run64Rows.map Grid.ofRows
private theorem box23791_8_gram42_run64_eq : (box23791_8_gram42_run32.bind (run row23791Orientation.signs 30 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863)) = box23791_8_gram42_run64 := by decide +kernel

private theorem box23791_8_gram42_run : box23791_8_gram36_right.bind (run row23791Orientation.signs 94 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b2739863b382635261528132826173215321213071203210b273b38281328261813273219160213071203210b2876152605287328721732150212130732071203210) = box23791_8_gram42_run64 :=
  run_from_eq row23791Orientation.signs 32 62 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b2739863b382635261528132826173215321213071203210b273b38281328261813273219160213071203210b2876152605287328721732150212130732071203210 box23791_8_gram42_run0_eq (run_from_eq row23791Orientation.signs 32 30 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b273 box23791_8_gram42_run32_eq (box23791_8_gram42_run64_eq))

private def box23791_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram42_run64 0 0 0 7 (185696649917651) false).map Grid.toRows)
private def box23791_8_gram42_left : Option (Grid 12) := box23791_8_gram42_leftRows.map Grid.ofRows
private theorem box23791_8_gram42_left_eq : splitChild? row23791Orientation.signs box23791_8_gram42_run64 0 0 0 7 (185696649917651) false = box23791_8_gram42_left := by decide +kernel

private def box23791_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram42_run64 0 0 0 7 (185696649917651) true).map Grid.toRows)
private def box23791_8_gram42_right : Option (Grid 12) := box23791_8_gram42_rightRows.map Grid.ofRows
private theorem box23791_8_gram42_right_eq : splitChild? row23791Orientation.signs box23791_8_gram42_run64 0 0 0 7 (185696649917651) true = box23791_8_gram42_right := by decide +kernel

private def box23791_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram42_left.bind (run row23791Orientation.signs 32 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b382738275327481648142814061943164909480b27387b284b243b2b382738264b1b68164814281b184b27387b284b2b382b182916284b19231b184b273b38291628732923173217120))).map Grid.toRows)
private def box23791_8_gram43_run0 : Option (Grid 12) := box23791_8_gram43_run0Rows.map Grid.ofRows
private theorem box23791_8_gram43_run0_eq : (box23791_8_gram42_left.bind (run row23791Orientation.signs 32 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b382738275327481648142814061943164909480b27387b284b243b2b382738264b1b68164814281b184b27387b284b2b382b182916284b19231b184b273b38291628732923173217120)) = box23791_8_gram43_run0 := by decide +kernel

private def box23791_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram43_run0.bind (run row23791Orientation.signs 22 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b3827382753274816481))).map Grid.toRows)
private def box23791_8_gram43_run32 : Option (Grid 12) := box23791_8_gram43_run32Rows.map Grid.ofRows
private theorem box23791_8_gram43_run32_eq : (box23791_8_gram43_run0.bind (run row23791Orientation.signs 22 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b3827382753274816481)) = box23791_8_gram43_run32 := by decide +kernel

private theorem box23791_8_gram43_run : box23791_8_gram42_left.bind (run row23791Orientation.signs 54 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b382738275327481648142814061943164909480b27387b284b243b2b382738264b1b68164814281b184b27387b284b2b382b182916284b19231b184b273b38291628732923173217120) = box23791_8_gram43_run32 :=
  run_from_eq row23791Orientation.signs 32 22 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b382738275327481648142814061943164909480b27387b284b243b2b382738264b1b68164814281b184b27387b284b2b382b182916284b19231b184b273b38291628732923173217120 box23791_8_gram43_run0_eq (box23791_8_gram43_run32_eq)

def box23791_8_gram43 : Tree 12 := .close 54 0xb084b064806484b2b082648142818461426140616490946094a797a4b273975384b2b382738275327481648142814061943164909480b27387b284b243b2b382738264b1b68164814281b184b27387b284b2b382b182916284b19231b184b273b38291628732923173217120
private theorem box23791_8_gram43_checked : box23791_8_gram43.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box23791_8_gram43_run (by decide +kernel)

private def box23791_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_gram42_right.bind (run row23791Orientation.signs 9 0x32b7b283b372b273738287b2b273b3727320))).map Grid.toRows)
private def box23791_8_gram44_run0 : Option (Grid 12) := box23791_8_gram44_run0Rows.map Grid.ofRows
private theorem box23791_8_gram44_run0_eq : (box23791_8_gram42_right.bind (run row23791Orientation.signs 9 0x32b7b283b372b273738287b2b273b3727320)) = box23791_8_gram44_run0 := by decide +kernel

private theorem box23791_8_gram44_run : box23791_8_gram42_right.bind (run row23791Orientation.signs 9 0x32b7b283b372b273738287b2b273b3727320) = box23791_8_gram44_run0 :=
  box23791_8_gram44_run0_eq

def box23791_8_gram44 : Tree 12 := .close 9 0x32b7b283b372b273738287b2b273b3727320
private theorem box23791_8_gram44_checked : box23791_8_gram44.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box23791_8_gram44_run (by decide +kernel)

def box23791_8_gram42 : Tree 12 := .split 94 0xb273b3824251b273b382916254818261923191869283b2739863b38291626352853281328032428182618061923173217120321091869283b2739863b382916263526152605281328261923173215321502121307120321091869283b2739863b382916263526152813282619231732121307120321091869283b2739863b382635261528132826173215321213071203210b273b38281328261813273219160213071203210b2876152605287328721732150212130732071203210 0 7 (185696649917651) box23791_8_gram43 box23791_8_gram44
private theorem box23791_8_gram42_checked : box23791_8_gram42.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram42_run box23791_8_gram42_left_eq box23791_8_gram42_right_eq box23791_8_gram43_checked box23791_8_gram44_checked

def box23791_8_gram36 : Tree 12 := .split 0 0x0 1 2 (83770129715390) box23791_8_gram37 box23791_8_gram42
private theorem box23791_8_gram36_checked : box23791_8_gram36.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram36_run box23791_8_gram36_left_eq box23791_8_gram36_right_eq box23791_8_gram37_checked box23791_8_gram42_checked

def box23791_8_gram24 : Tree 12 := .split 6 0x213032102130321021303210 0 7 (164280493534394) box23791_8_gram25 box23791_8_gram36
theorem box23791_8_gram24_checked : box23791_8_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23791_8_gram24_run box23791_8_gram24_left_eq box23791_8_gram24_right_eq box23791_8_gram25_checked box23791_8_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
