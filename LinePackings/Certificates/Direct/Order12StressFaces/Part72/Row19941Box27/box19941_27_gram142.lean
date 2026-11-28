module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram142_run : box19941_27_gram141_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram141_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram141_left

private def box19941_27_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram141_left 0 0 1 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram142_left : Option (Grid 12) := box19941_27_gram142_leftRows.map Grid.ofRows
private theorem box19941_27_gram142_left_eq : splitChild? row19941Orientation.signs box19941_27_gram141_left 0 0 1 11 (96003797649717) false = box19941_27_gram142_left := by decide +kernel

private def box19941_27_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram141_left 0 0 1 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram142_right : Option (Grid 12) := box19941_27_gram142_rightRows.map Grid.ofRows
private theorem box19941_27_gram142_right_eq : splitChild? row19941Orientation.signs box19941_27_gram141_left 0 0 1 11 (96003797649717) true = box19941_27_gram142_right := by decide +kernel

private def box19941_27_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram142_left.bind (run row19941Orientation.signs 2 0xb731b031))).map Grid.toRows)
private def box19941_27_gram143_run0 : Option (Grid 12) := box19941_27_gram143_run0Rows.map Grid.ofRows
private theorem box19941_27_gram143_run0_eq : (box19941_27_gram142_left.bind (run row19941Orientation.signs 2 0xb731b031)) = box19941_27_gram143_run0 := by decide +kernel

private theorem box19941_27_gram143_run : box19941_27_gram142_left.bind (run row19941Orientation.signs 2 0xb731b031) = box19941_27_gram143_run0 :=
  box19941_27_gram143_run0_eq

private def box19941_27_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram143_run0 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram143_left : Option (Grid 12) := box19941_27_gram143_leftRows.map Grid.ofRows
private theorem box19941_27_gram143_left_eq : splitChild? row19941Orientation.signs box19941_27_gram143_run0 0 0 4 11 (50821322375375) false = box19941_27_gram143_left := by decide +kernel

private def box19941_27_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram143_run0 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram143_right : Option (Grid 12) := box19941_27_gram143_rightRows.map Grid.ofRows
private theorem box19941_27_gram143_right_eq : splitChild? row19941Orientation.signs box19941_27_gram143_run0 0 0 4 11 (50821322375375) true = box19941_27_gram143_right := by decide +kernel

private theorem box19941_27_gram144_run : box19941_27_gram143_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram143_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram143_left

private def box19941_27_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram143_left 0 0 3 11 (-130946627281564) false).map Grid.toRows)
private def box19941_27_gram144_left : Option (Grid 12) := box19941_27_gram144_leftRows.map Grid.ofRows
private theorem box19941_27_gram144_left_eq : splitChild? row19941Orientation.signs box19941_27_gram143_left 0 0 3 11 (-130946627281564) false = box19941_27_gram144_left := by decide +kernel

private def box19941_27_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram143_left 0 0 3 11 (-130946627281564) true).map Grid.toRows)
private def box19941_27_gram144_right : Option (Grid 12) := box19941_27_gram144_rightRows.map Grid.ofRows
private theorem box19941_27_gram144_right_eq : splitChild? row19941Orientation.signs box19941_27_gram143_left 0 0 3 11 (-130946627281564) true = box19941_27_gram144_right := by decide +kernel

private def box19941_27_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram144_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram145_run0 : Option (Grid 12) := box19941_27_gram145_run0Rows.map Grid.ofRows
private theorem box19941_27_gram145_run0_eq : (box19941_27_gram144_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram145_run0 := by decide +kernel

private theorem box19941_27_gram145_run : box19941_27_gram144_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram145_run0 :=
  box19941_27_gram145_run0_eq

def box19941_27_gram145 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram145_checked : box19941_27_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram144_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram145_run (by decide +kernel)

private def box19941_27_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram144_right.bind (run row19941Orientation.signs 13 0x653263b8b6716571612071838173605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram146_run0 : Option (Grid 12) := box19941_27_gram146_run0Rows.map Grid.ofRows
private theorem box19941_27_gram146_run0_eq : (box19941_27_gram144_right.bind (run row19941Orientation.signs 13 0x653263b8b6716571612071838173605250b1b073708187b381b3)) = box19941_27_gram146_run0 := by decide +kernel

private theorem box19941_27_gram146_run : box19941_27_gram144_right.bind (run row19941Orientation.signs 13 0x653263b8b6716571612071838173605250b1b073708187b381b3) = box19941_27_gram146_run0 :=
  box19941_27_gram146_run0_eq

private def box19941_27_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram146_run0 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram146_left : Option (Grid 12) := box19941_27_gram146_leftRows.map Grid.ofRows
private theorem box19941_27_gram146_left_eq : splitChild? row19941Orientation.signs box19941_27_gram146_run0 0 0 1 11 (84708178831131) false = box19941_27_gram146_left := by decide +kernel

private def box19941_27_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram146_run0 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram146_right : Option (Grid 12) := box19941_27_gram146_rightRows.map Grid.ofRows
private theorem box19941_27_gram146_right_eq : splitChild? row19941Orientation.signs box19941_27_gram146_run0 0 0 1 11 (84708178831131) true = box19941_27_gram146_right := by decide +kernel

private def box19941_27_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram146_left.bind (run row19941Orientation.signs 5 0x605243b150b1b731b031))).map Grid.toRows)
private def box19941_27_gram147_run0 : Option (Grid 12) := box19941_27_gram147_run0Rows.map Grid.ofRows
private theorem box19941_27_gram147_run0_eq : (box19941_27_gram146_left.bind (run row19941Orientation.signs 5 0x605243b150b1b731b031)) = box19941_27_gram147_run0 := by decide +kernel

private theorem box19941_27_gram147_run : box19941_27_gram146_left.bind (run row19941Orientation.signs 5 0x605243b150b1b731b031) = box19941_27_gram147_run0 :=
  box19941_27_gram147_run0_eq

private def box19941_27_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram147_run0 0 0 4 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram147_left : Option (Grid 12) := box19941_27_gram147_leftRows.map Grid.ofRows
private theorem box19941_27_gram147_left_eq : splitChild? row19941Orientation.signs box19941_27_gram147_run0 0 0 4 11 (39525703556789) false = box19941_27_gram147_left := by decide +kernel

private def box19941_27_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram147_run0 0 0 4 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram147_right : Option (Grid 12) := box19941_27_gram147_rightRows.map Grid.ofRows
private theorem box19941_27_gram147_right_eq : splitChild? row19941Orientation.signs box19941_27_gram147_run0 0 0 4 11 (39525703556789) true = box19941_27_gram147_right := by decide +kernel

private def box19941_27_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram147_left.bind (run row19941Orientation.signs 13 0x5362321021535362321063a72153a341534143baa1b454b143b1))).map Grid.toRows)
private def box19941_27_gram148_run0 : Option (Grid 12) := box19941_27_gram148_run0Rows.map Grid.ofRows
private theorem box19941_27_gram148_run0_eq : (box19941_27_gram147_left.bind (run row19941Orientation.signs 13 0x5362321021535362321063a72153a341534143baa1b454b143b1)) = box19941_27_gram148_run0 := by decide +kernel

private theorem box19941_27_gram148_run : box19941_27_gram147_left.bind (run row19941Orientation.signs 13 0x5362321021535362321063a72153a341534143baa1b454b143b1) = box19941_27_gram148_run0 :=
  box19941_27_gram148_run0_eq

def box19941_27_gram148 : Tree 12 := .close 13 0x5362321021535362321063a72153a341534143baa1b454b143b1
private theorem box19941_27_gram148_checked : box19941_27_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram148_run (by decide +kernel)

private def box19941_27_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram147_right.bind (run row19941Orientation.signs 22 0x60b4b6a7a6306320a0b460b4403164b043bab6a72153b671a671a051a34153414031612043baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram149_run0 : Option (Grid 12) := box19941_27_gram149_run0Rows.map Grid.ofRows
private theorem box19941_27_gram149_run0_eq : (box19941_27_gram147_right.bind (run row19941Orientation.signs 22 0x60b4b6a7a6306320a0b460b4403164b043bab6a72153b671a671a051a34153414031612043baa5b4a1b454b1)) = box19941_27_gram149_run0 := by decide +kernel

private theorem box19941_27_gram149_run : box19941_27_gram147_right.bind (run row19941Orientation.signs 22 0x60b4b6a7a6306320a0b460b4403164b043bab6a72153b671a671a051a34153414031612043baa5b4a1b454b1) = box19941_27_gram149_run0 :=
  box19941_27_gram149_run0_eq

private def box19941_27_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram149_run0 0 0 3 11 (-124770831284227) false).map Grid.toRows)
private def box19941_27_gram149_left : Option (Grid 12) := box19941_27_gram149_leftRows.map Grid.ofRows
private theorem box19941_27_gram149_left_eq : splitChild? row19941Orientation.signs box19941_27_gram149_run0 0 0 3 11 (-124770831284227) false = box19941_27_gram149_left := by decide +kernel

private def box19941_27_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram149_run0 0 0 3 11 (-124770831284227) true).map Grid.toRows)
private def box19941_27_gram149_right : Option (Grid 12) := box19941_27_gram149_rightRows.map Grid.ofRows
private theorem box19941_27_gram149_right_eq : splitChild? row19941Orientation.signs box19941_27_gram149_run0 0 0 3 11 (-124770831284227) true = box19941_27_gram149_right := by decide +kernel

private def box19941_27_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram149_left.bind (run row19941Orientation.signs 32 0x809480a390629271976184b061b460b49184a8b37183817380737253215361526052653263b150b19781b671a34153417531403184b0321043bab6a787b381b371b370b3b0732153a3b153b143b1b731b03164b0a6306120))).map Grid.toRows)
private def box19941_27_gram150_run0 : Option (Grid 12) := box19941_27_gram150_run0Rows.map Grid.ofRows
private theorem box19941_27_gram150_run0_eq : (box19941_27_gram149_left.bind (run row19941Orientation.signs 32 0x809480a390629271976184b061b460b49184a8b37183817380737253215361526052653263b150b19781b671a34153417531403184b0321043bab6a787b381b371b370b3b0732153a3b153b143b1b731b03164b0a6306120)) = box19941_27_gram150_run0 := by decide +kernel

private def box19941_27_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram150_run0.bind (run row19941Orientation.signs 12 0x809480a390629271976184b061b460b49184a8b371838173))).map Grid.toRows)
private def box19941_27_gram150_run32 : Option (Grid 12) := box19941_27_gram150_run32Rows.map Grid.ofRows
private theorem box19941_27_gram150_run32_eq : (box19941_27_gram150_run0.bind (run row19941Orientation.signs 12 0x809480a390629271976184b061b460b49184a8b371838173)) = box19941_27_gram150_run32 := by decide +kernel

private theorem box19941_27_gram150_run : box19941_27_gram149_left.bind (run row19941Orientation.signs 44 0x809480a390629271976184b061b460b49184a8b37183817380737253215361526052653263b150b19781b671a34153417531403184b0321043bab6a787b381b371b370b3b0732153a3b153b143b1b731b03164b0a6306120) = box19941_27_gram150_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809480a390629271976184b061b460b49184a8b37183817380737253215361526052653263b150b19781b671a34153417531403184b0321043bab6a787b381b371b370b3b0732153a3b153b143b1b731b03164b0a6306120 box19941_27_gram150_run0_eq (box19941_27_gram150_run32_eq)

def box19941_27_gram150 : Tree 12 := .close 44 0x809480a390629271976184b061b460b49184a8b37183817380737253215361526052653263b150b19781b671a34153417531403184b0321043bab6a787b381b371b370b3b0732153a3b153b143b1b731b03164b0a6306120
private theorem box19941_27_gram150_checked : box19941_27_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram149_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram150_run (by decide +kernel)

private def box19941_27_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram149_right.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a6302130632061203210b6a7a0b460b480a3718381732153605250b1b6715341403164b0a630612043bab6a760b4a8b387b381b370b3b073b67164b0a6302130632061203210))).map Grid.toRows)
private def box19941_27_gram151_run0 : Option (Grid 12) := box19941_27_gram151_run0Rows.map Grid.ofRows
private theorem box19941_27_gram151_run0_eq : (box19941_27_gram149_right.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a6302130632061203210b6a7a0b460b480a3718381732153605250b1b6715341403164b0a630612043bab6a760b4a8b387b381b370b3b073b67164b0a6302130632061203210)) = box19941_27_gram151_run0 := by decide +kernel

private def box19941_27_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram151_run0.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a63021306320))).map Grid.toRows)
private def box19941_27_gram151_run32 : Option (Grid 12) := box19941_27_gram151_run32Rows.map Grid.ofRows
private theorem box19941_27_gram151_run32_eq : (box19941_27_gram151_run0.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a63021306320)) = box19941_27_gram151_run32 := by decide +kernel

private def box19941_27_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram151_run32.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180))).map Grid.toRows)
private def box19941_27_gram151_run64 : Option (Grid 12) := box19941_27_gram151_run64Rows.map Grid.ofRows
private theorem box19941_27_gram151_run64_eq : (box19941_27_gram151_run32.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180)) = box19941_27_gram151_run64 := by decide +kernel

private def box19941_27_gram151_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram151_run64.bind (run row19941Orientation.signs 20 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251))).map Grid.toRows)
private def box19941_27_gram151_run96 : Option (Grid 12) := box19941_27_gram151_run96Rows.map Grid.ofRows
private theorem box19941_27_gram151_run96_eq : (box19941_27_gram151_run64.bind (run row19941Orientation.signs 20 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251)) = box19941_27_gram151_run96 := by decide +kernel

private theorem box19941_27_gram151_run : box19941_27_gram149_right.bind (run row19941Orientation.signs 116 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a6302130632061203210b6a7a0b460b480a3718381732153605250b1b6715341403164b0a630612043bab6a760b4a8b387b381b370b3b073b67164b0a6302130632061203210) = box19941_27_gram151_run96 :=
  run_from_eq row19941Orientation.signs 32 84 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a6302130632061203210b6a7a0b460b480a3718381732153605250b1b6715341403164b0a630612043bab6a760b4a8b387b381b370b3b073b67164b0a6302130632061203210 box19941_27_gram151_run0_eq (run_from_eq row19941Orientation.signs 32 52 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a63021306320 box19941_27_gram151_run32_eq (run_from_eq row19941Orientation.signs 32 20 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180 box19941_27_gram151_run64_eq (box19941_27_gram151_run96_eq)))

def box19941_27_gram151 : Tree 12 := .close 116 0x4098809480a39062923184b093b0b980b9402130321093b891b4a0b460b42153906292b1b671b251b051b9806180b940213032108694918480a321539062506292b1b251b05184b064b0b980213032109076b265a0b460b421535062653263b19781b671b0516180b94021303210907660b4869491849084215350629781b671904184b064b0213061203210b6a760b4918480a3718381732153b671a05184b064b0a6302130632061203210b6a7a0b460b480a3718381732153605250b1b6715341403164b0a630612043bab6a760b4a8b387b381b370b3b073b67164b0a6302130632061203210
private theorem box19941_27_gram151_checked : box19941_27_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram149_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram151_run (by decide +kernel)

def box19941_27_gram149 : Tree 12 := .split 22 0x60b4b6a7a6306320a0b460b4403164b043bab6a72153b671a671a051a34153414031612043baa5b4a1b454b1 3 11 (-124770831284227) box19941_27_gram150 box19941_27_gram151
private theorem box19941_27_gram149_checked : box19941_27_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram147_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram149_run box19941_27_gram149_left_eq box19941_27_gram149_right_eq box19941_27_gram150_checked box19941_27_gram151_checked

def box19941_27_gram147 : Tree 12 := .split 5 0x605243b150b1b731b031 4 11 (39525703556789) box19941_27_gram148 box19941_27_gram149
private theorem box19941_27_gram147_checked : box19941_27_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram147_run box19941_27_gram147_left_eq box19941_27_gram147_right_eq box19941_27_gram148_checked box19941_27_gram149_checked

private def box19941_27_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram146_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram152_run0 : Option (Grid 12) := box19941_27_gram152_run0Rows.map Grid.ofRows
private theorem box19941_27_gram152_run0_eq : (box19941_27_gram146_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram152_run0 := by decide +kernel

private theorem box19941_27_gram152_run : box19941_27_gram146_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram152_run0 :=
  box19941_27_gram152_run0_eq

def box19941_27_gram152 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram152_checked : box19941_27_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram152_run (by decide +kernel)

def box19941_27_gram146 : Tree 12 := .split 13 0x653263b8b6716571612071838173605250b1b073708187b381b3 1 11 (84708178831131) box19941_27_gram147 box19941_27_gram152
private theorem box19941_27_gram146_checked : box19941_27_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram144_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram146_run box19941_27_gram146_left_eq box19941_27_gram146_right_eq box19941_27_gram147_checked box19941_27_gram152_checked

def box19941_27_gram144 : Tree 12 := .split 0 0x0 3 11 (-130946627281564) box19941_27_gram145 box19941_27_gram146
private theorem box19941_27_gram144_checked : box19941_27_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram143_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram144_run box19941_27_gram144_left_eq box19941_27_gram144_right_eq box19941_27_gram145_checked box19941_27_gram146_checked

private def box19941_27_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram143_right.bind (run row19941Orientation.signs 7 0xb0737081b34187b381b343b1b341))).map Grid.toRows)
private def box19941_27_gram153_run0 : Option (Grid 12) := box19941_27_gram153_run0Rows.map Grid.ofRows
private theorem box19941_27_gram153_run0_eq : (box19941_27_gram143_right.bind (run row19941Orientation.signs 7 0xb0737081b34187b381b343b1b341)) = box19941_27_gram153_run0 := by decide +kernel

private theorem box19941_27_gram153_run : box19941_27_gram143_right.bind (run row19941Orientation.signs 7 0xb0737081b34187b381b343b1b341) = box19941_27_gram153_run0 :=
  box19941_27_gram153_run0_eq

private def box19941_27_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram153_run0 0 0 1 11 (84708178831131) false).map Grid.toRows)
private def box19941_27_gram153_left : Option (Grid 12) := box19941_27_gram153_leftRows.map Grid.ofRows
private theorem box19941_27_gram153_left_eq : splitChild? row19941Orientation.signs box19941_27_gram153_run0 0 0 1 11 (84708178831131) false = box19941_27_gram153_left := by decide +kernel

private def box19941_27_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram153_run0 0 0 1 11 (84708178831131) true).map Grid.toRows)
private def box19941_27_gram153_right : Option (Grid 12) := box19941_27_gram153_rightRows.map Grid.ofRows
private theorem box19941_27_gram153_right_eq : splitChild? row19941Orientation.signs box19941_27_gram153_run0 0 0 1 11 (84708178831131) true = box19941_27_gram153_right := by decide +kernel

private def box19941_27_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram153_left.bind (run row19941Orientation.signs 10 0x6052b07370816571612087b3605250b1b731b031))).map Grid.toRows)
private def box19941_27_gram154_run0 : Option (Grid 12) := box19941_27_gram154_run0Rows.map Grid.ofRows
private theorem box19941_27_gram154_run0_eq : (box19941_27_gram153_left.bind (run row19941Orientation.signs 10 0x6052b07370816571612087b3605250b1b731b031)) = box19941_27_gram154_run0 := by decide +kernel

private theorem box19941_27_gram154_run : box19941_27_gram153_left.bind (run row19941Orientation.signs 10 0x6052b07370816571612087b3605250b1b731b031) = box19941_27_gram154_run0 :=
  box19941_27_gram154_run0_eq

private def box19941_27_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram154_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram154_left : Option (Grid 12) := box19941_27_gram154_leftRows.map Grid.ofRows
private theorem box19941_27_gram154_left_eq : splitChild? row19941Orientation.signs box19941_27_gram154_run0 0 0 4 11 (62116941193960) false = box19941_27_gram154_left := by decide +kernel

private def box19941_27_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram154_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram154_right : Option (Grid 12) := box19941_27_gram154_rightRows.map Grid.ofRows
private theorem box19941_27_gram154_right_eq : splitChild? row19941Orientation.signs box19941_27_gram154_run0 0 0 4 11 (62116941193960) true = box19941_27_gram154_right := by decide +kernel

private def box19941_27_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram154_left.bind (run row19941Orientation.signs 32 0x60b464b1b67161b464b1b6a7a630632061206052653250b1b671a051a0b4b07350b140b1a051b341632043bab073a671b341a341703184b0612043ba71baa5b4a1b454b143b140b1b341))).map Grid.toRows)
private def box19941_27_gram155_run0 : Option (Grid 12) := box19941_27_gram155_run0Rows.map Grid.ofRows
private theorem box19941_27_gram155_run0_eq : (box19941_27_gram154_left.bind (run row19941Orientation.signs 32 0x60b464b1b67161b464b1b6a7a630632061206052653250b1b671a051a0b4b07350b140b1a051b341632043bab073a671b341a341703184b0612043ba71baa5b4a1b454b143b140b1b341)) = box19941_27_gram155_run0 := by decide +kernel

private def box19941_27_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram155_run0.bind (run row19941Orientation.signs 5 0x60b464b1b67161b464b1))).map Grid.toRows)
private def box19941_27_gram155_run32 : Option (Grid 12) := box19941_27_gram155_run32Rows.map Grid.ofRows
private theorem box19941_27_gram155_run32_eq : (box19941_27_gram155_run0.bind (run row19941Orientation.signs 5 0x60b464b1b67161b464b1)) = box19941_27_gram155_run32 := by decide +kernel

private theorem box19941_27_gram155_run : box19941_27_gram154_left.bind (run row19941Orientation.signs 37 0x60b464b1b67161b464b1b6a7a630632061206052653250b1b671a051a0b4b07350b140b1a051b341632043bab073a671b341a341703184b0612043ba71baa5b4a1b454b143b140b1b341) = box19941_27_gram155_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x60b464b1b67161b464b1b6a7a630632061206052653250b1b671a051a0b4b07350b140b1a051b341632043bab073a671b341a341703184b0612043ba71baa5b4a1b454b143b140b1b341 box19941_27_gram155_run0_eq (box19941_27_gram155_run32_eq)

private def box19941_27_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram155_run32 0 0 3 11 (-124929992143013) false).map Grid.toRows)
private def box19941_27_gram155_left : Option (Grid 12) := box19941_27_gram155_leftRows.map Grid.ofRows
private theorem box19941_27_gram155_left_eq : splitChild? row19941Orientation.signs box19941_27_gram155_run32 0 0 3 11 (-124929992143013) false = box19941_27_gram155_left := by decide +kernel

private def box19941_27_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram155_run32 0 0 3 11 (-124929992143013) true).map Grid.toRows)
private def box19941_27_gram155_right : Option (Grid 12) := box19941_27_gram155_rightRows.map Grid.ofRows
private theorem box19941_27_gram155_right_eq : splitChild? row19941Orientation.signs box19941_27_gram155_run32 0 0 3 11 (-124929992143013) true = box19941_27_gram155_right := by decide +kernel

private def box19941_27_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram155_left.bind (run row19941Orientation.signs 32 0x80949062605292b150b1b981b25184b021303210b26560b4b97491748173807340b197812130321074ba71bab6a7918487b381b370b3b0732153a6b164b153b1b671b731b031a6306120))).map Grid.toRows)
private def box19941_27_gram156_run0 : Option (Grid 12) := box19941_27_gram156_run0Rows.map Grid.ofRows
private theorem box19941_27_gram156_run0_eq : (box19941_27_gram155_left.bind (run row19941Orientation.signs 32 0x80949062605292b150b1b981b25184b021303210b26560b4b97491748173807340b197812130321074ba71bab6a7918487b381b370b3b0732153a6b164b153b1b671b731b031a6306120)) = box19941_27_gram156_run0 := by decide +kernel

private def box19941_27_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram156_run0.bind (run row19941Orientation.signs 5 0x80949062605292b150b1))).map Grid.toRows)
private def box19941_27_gram156_run32 : Option (Grid 12) := box19941_27_gram156_run32Rows.map Grid.ofRows
private theorem box19941_27_gram156_run32_eq : (box19941_27_gram156_run0.bind (run row19941Orientation.signs 5 0x80949062605292b150b1)) = box19941_27_gram156_run32 := by decide +kernel

private theorem box19941_27_gram156_run : box19941_27_gram155_left.bind (run row19941Orientation.signs 37 0x80949062605292b150b1b981b25184b021303210b26560b4b97491748173807340b197812130321074ba71bab6a7918487b381b370b3b0732153a6b164b153b1b671b731b031a6306120) = box19941_27_gram156_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x80949062605292b150b1b981b25184b021303210b26560b4b97491748173807340b197812130321074ba71bab6a7918487b381b370b3b0732153a6b164b153b1b671b731b031a6306120 box19941_27_gram156_run0_eq (box19941_27_gram156_run32_eq)

def box19941_27_gram156 : Tree 12 := .close 37 0x80949062605292b150b1b981b25184b021303210b26560b4b97491748173807340b197812130321074ba71bab6a7918487b381b370b3b0732153a6b164b153b1b671b731b031a6306120
private theorem box19941_27_gram156_checked : box19941_27_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram155_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram156_run (by decide +kernel)

private def box19941_27_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram155_right.bind (run row19941Orientation.signs 32 0x61b464b1b6a7b671a630612060b4b6a79781b671a05184b0a63063206120a0b460b4918481738073605264b150b140b1b6716120b6a761b460b487b381b370b3b073a3b1a630))).map Grid.toRows)
private def box19941_27_gram157_run0 : Option (Grid 12) := box19941_27_gram157_run0Rows.map Grid.ofRows
private theorem box19941_27_gram157_run0_eq : (box19941_27_gram155_right.bind (run row19941Orientation.signs 32 0x61b464b1b6a7b671a630612060b4b6a79781b671a05184b0a63063206120a0b460b4918481738073605264b150b140b1b6716120b6a761b460b487b381b370b3b073a3b1a630)) = box19941_27_gram157_run0 := by decide +kernel

private def box19941_27_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram157_run0.bind (run row19941Orientation.signs 3 0x61b464b1b6a7))).map Grid.toRows)
private def box19941_27_gram157_run32 : Option (Grid 12) := box19941_27_gram157_run32Rows.map Grid.ofRows
private theorem box19941_27_gram157_run32_eq : (box19941_27_gram157_run0.bind (run row19941Orientation.signs 3 0x61b464b1b6a7)) = box19941_27_gram157_run32 := by decide +kernel

private theorem box19941_27_gram157_run : box19941_27_gram155_right.bind (run row19941Orientation.signs 35 0x61b464b1b6a7b671a630612060b4b6a79781b671a05184b0a63063206120a0b460b4918481738073605264b150b140b1b6716120b6a761b460b487b381b370b3b073a3b1a630) = box19941_27_gram157_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x61b464b1b6a7b671a630612060b4b6a79781b671a05184b0a63063206120a0b460b4918481738073605264b150b140b1b6716120b6a761b460b487b381b370b3b073a3b1a630 box19941_27_gram157_run0_eq (box19941_27_gram157_run32_eq)

private def box19941_27_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram157_run32 0 0 1 11 (79060369421838) false).map Grid.toRows)
private def box19941_27_gram157_left : Option (Grid 12) := box19941_27_gram157_leftRows.map Grid.ofRows
private theorem box19941_27_gram157_left_eq : splitChild? row19941Orientation.signs box19941_27_gram157_run32 0 0 1 11 (79060369421838) false = box19941_27_gram157_left := by decide +kernel

private def box19941_27_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram157_run32 0 0 1 11 (79060369421838) true).map Grid.toRows)
private def box19941_27_gram157_right : Option (Grid 12) := box19941_27_gram157_rightRows.map Grid.ofRows
private theorem box19941_27_gram157_right_eq : splitChild? row19941Orientation.signs box19941_27_gram157_run32 0 0 1 11 (79060369421838) true = box19941_27_gram157_right := by decide +kernel

private def box19941_27_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram157_left.bind (run row19941Orientation.signs 32 0x40988094906292b1b980b940b26560b49062653292b1b671b98061809076b26560b48694918464b19781b671904184b06180b94086949184817380739041703184b064b071ba9076a1b487b3605250b140b1b251b731b031))).map Grid.toRows)
private def box19941_27_gram158_run0 : Option (Grid 12) := box19941_27_gram158_run0Rows.map Grid.ofRows
private theorem box19941_27_gram158_run0_eq : (box19941_27_gram157_left.bind (run row19941Orientation.signs 32 0x40988094906292b1b980b940b26560b49062653292b1b671b98061809076b26560b48694918464b19781b671904184b06180b94086949184817380739041703184b064b071ba9076a1b487b3605250b140b1b251b731b031)) = box19941_27_gram158_run0 := by decide +kernel

private def box19941_27_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram158_run0.bind (run row19941Orientation.signs 12 0x40988094906292b1b980b940b26560b49062653292b1b671))).map Grid.toRows)
private def box19941_27_gram158_run32 : Option (Grid 12) := box19941_27_gram158_run32Rows.map Grid.ofRows
private theorem box19941_27_gram158_run32_eq : (box19941_27_gram158_run0.bind (run row19941Orientation.signs 12 0x40988094906292b1b980b940b26560b49062653292b1b671)) = box19941_27_gram158_run32 := by decide +kernel

private theorem box19941_27_gram158_run : box19941_27_gram157_left.bind (run row19941Orientation.signs 44 0x40988094906292b1b980b940b26560b49062653292b1b671b98061809076b26560b48694918464b19781b671904184b06180b94086949184817380739041703184b064b071ba9076a1b487b3605250b140b1b251b731b031) = box19941_27_gram158_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x40988094906292b1b980b940b26560b49062653292b1b671b98061809076b26560b48694918464b19781b671904184b06180b94086949184817380739041703184b064b071ba9076a1b487b3605250b140b1b251b731b031 box19941_27_gram158_run0_eq (box19941_27_gram158_run32_eq)

def box19941_27_gram158 : Tree 12 := .close 44 0x40988094906292b1b980b940b26560b49062653292b1b671b98061809076b26560b48694918464b19781b671904184b06180b94086949184817380739041703184b064b071ba9076a1b487b3605250b140b1b251b731b031
private theorem box19941_27_gram158_checked : box19941_27_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram158_run (by decide +kernel)

private def box19941_27_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram157_right.bind (run row19941Orientation.signs 32 0x84b084904098809490848073b063906260526532927197617261904184b063b061b0b6302130321071bab6a7a1b461b460b4918487b381b380b370b3a6537253215360526532a5b164b1a3b163b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram159_run0 : Option (Grid 12) := box19941_27_gram159_run0Rows.map Grid.ofRows
private theorem box19941_27_gram159_run0_eq : (box19941_27_gram157_right.bind (run row19941Orientation.signs 32 0x84b084904098809490848073b063906260526532927197617261904184b063b061b0b6302130321071bab6a7a1b461b460b4918487b381b380b370b3a6537253215360526532a5b164b1a3b163b153b150b140b1b671b731b031)) = box19941_27_gram159_run0 := by decide +kernel

private def box19941_27_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram159_run0.bind (run row19941Orientation.signs 13 0x84b084904098809490848073b063906260526532927197617261))).map Grid.toRows)
private def box19941_27_gram159_run32 : Option (Grid 12) := box19941_27_gram159_run32Rows.map Grid.ofRows
private theorem box19941_27_gram159_run32_eq : (box19941_27_gram159_run0.bind (run row19941Orientation.signs 13 0x84b084904098809490848073b063906260526532927197617261)) = box19941_27_gram159_run32 := by decide +kernel

private theorem box19941_27_gram159_run : box19941_27_gram157_right.bind (run row19941Orientation.signs 45 0x84b084904098809490848073b063906260526532927197617261904184b063b061b0b6302130321071bab6a7a1b461b460b4918487b381b380b370b3a6537253215360526532a5b164b1a3b163b153b150b140b1b671b731b031) = box19941_27_gram159_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x84b084904098809490848073b063906260526532927197617261904184b063b061b0b6302130321071bab6a7a1b461b460b4918487b381b380b370b3a6537253215360526532a5b164b1a3b163b153b150b140b1b671b731b031 box19941_27_gram159_run0_eq (box19941_27_gram159_run32_eq)

def box19941_27_gram159 : Tree 12 := .close 45 0x84b084904098809490848073b063906260526532927197617261904184b063b061b0b6302130321071bab6a7a1b461b460b4918487b381b380b370b3a6537253215360526532a5b164b1a3b163b153b150b140b1b671b731b031
private theorem box19941_27_gram159_checked : box19941_27_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram157_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram159_run (by decide +kernel)

def box19941_27_gram157 : Tree 12 := .split 35 0x61b464b1b6a7b671a630612060b4b6a79781b671a05184b0a63063206120a0b460b4918481738073605264b150b140b1b6716120b6a761b460b487b381b370b3b073a3b1a630 1 11 (79060369421838) box19941_27_gram158 box19941_27_gram159
private theorem box19941_27_gram157_checked : box19941_27_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram155_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram157_run box19941_27_gram157_left_eq box19941_27_gram157_right_eq box19941_27_gram158_checked box19941_27_gram159_checked

def box19941_27_gram155 : Tree 12 := .split 37 0x60b464b1b67161b464b1b6a7a630632061206052653250b1b671a051a0b4b07350b140b1a051b341632043bab073a671b341a341703184b0612043ba71baa5b4a1b454b143b140b1b341 3 11 (-124929992143013) box19941_27_gram156 box19941_27_gram157
private theorem box19941_27_gram155_checked : box19941_27_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram154_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram155_run box19941_27_gram155_left_eq box19941_27_gram155_right_eq box19941_27_gram156_checked box19941_27_gram157_checked

private def box19941_27_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram154_right.bind (run row19941Orientation.signs 32 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b4b6a7a67464b1b671b6a7a671703184b0612074ba71baa1b440b1))).map Grid.toRows)
private def box19941_27_gram160_run0 : Option (Grid 12) := box19941_27_gram160_run0Rows.map Grid.ofRows
private theorem box19941_27_gram160_run0_eq : (box19941_27_gram154_right.bind (run row19941Orientation.signs 32 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b4b6a7a67464b1b671b6a7a671703184b0612074ba71baa1b440b1)) = box19941_27_gram160_run0 := by decide +kernel

private def box19941_27_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram160_run0.bind (run row19941Orientation.signs 17 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370))).map Grid.toRows)
private def box19941_27_gram160_run32 : Option (Grid 12) := box19941_27_gram160_run32Rows.map Grid.ofRows
private theorem box19941_27_gram160_run32_eq : (box19941_27_gram160_run0.bind (run row19941Orientation.signs 17 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370)) = box19941_27_gram160_run32 := by decide +kernel

private theorem box19941_27_gram160_run : box19941_27_gram154_right.bind (run row19941Orientation.signs 49 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b4b6a7a67464b1b671b6a7a671703184b0612074ba71baa1b440b1) = box19941_27_gram160_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b4b6a7a67464b1b671b6a7a671703184b0612074ba71baa1b440b1 box19941_27_gram160_run0_eq (box19941_27_gram160_run32_eq)

private def box19941_27_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram160_run32 0 0 3 11 (-127581410908623) false).map Grid.toRows)
private def box19941_27_gram160_left : Option (Grid 12) := box19941_27_gram160_leftRows.map Grid.ofRows
private theorem box19941_27_gram160_left_eq : splitChild? row19941Orientation.signs box19941_27_gram160_run32 0 0 3 11 (-127581410908623) false = box19941_27_gram160_left := by decide +kernel

private def box19941_27_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram160_run32 0 0 3 11 (-127581410908623) true).map Grid.toRows)
private def box19941_27_gram160_right : Option (Grid 12) := box19941_27_gram160_rightRows.map Grid.ofRows
private theorem box19941_27_gram160_right_eq : splitChild? row19941Orientation.signs box19941_27_gram160_run32 0 0 3 11 (-127581410908623) true = box19941_27_gram160_right := by decide +kernel

private def box19941_27_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram160_left.bind (run row19941Orientation.signs 32 0x90749062605292b1b98190819761b25190414031502121306120321074bab26561b460b4918484b381b32153605297b164b153b143b150b140b1b971b671b731b031))).map Grid.toRows)
private def box19941_27_gram161_run0 : Option (Grid 12) := box19941_27_gram161_run0Rows.map Grid.ofRows
private theorem box19941_27_gram161_run0_eq : (box19941_27_gram160_left.bind (run row19941Orientation.signs 32 0x90749062605292b1b98190819761b25190414031502121306120321074bab26561b460b4918484b381b32153605297b164b153b143b150b140b1b971b671b731b031)) = box19941_27_gram161_run0 := by decide +kernel

private def box19941_27_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram161_run0.bind (run row19941Orientation.signs 1 0x9074))).map Grid.toRows)
private def box19941_27_gram161_run32 : Option (Grid 12) := box19941_27_gram161_run32Rows.map Grid.ofRows
private theorem box19941_27_gram161_run32_eq : (box19941_27_gram161_run0.bind (run row19941Orientation.signs 1 0x9074)) = box19941_27_gram161_run32 := by decide +kernel

private theorem box19941_27_gram161_run : box19941_27_gram160_left.bind (run row19941Orientation.signs 33 0x90749062605292b1b98190819761b25190414031502121306120321074bab26561b460b4918484b381b32153605297b164b153b143b150b140b1b971b671b731b031) = box19941_27_gram161_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x90749062605292b1b98190819761b25190414031502121306120321074bab26561b460b4918484b381b32153605297b164b153b143b150b140b1b971b671b731b031 box19941_27_gram161_run0_eq (box19941_27_gram161_run32_eq)

def box19941_27_gram161 : Tree 12 := .close 33 0x90749062605292b1b98190819761b25190414031502121306120321074bab26561b460b4918484b381b32153605297b164b153b143b150b140b1b971b671b731b031
private theorem box19941_27_gram161_checked : box19941_27_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram160_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram161_run (by decide +kernel)

private def box19941_27_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram160_right.bind (run row19941Orientation.signs 32 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a674807361526052653264b150b140b1b6716370b6a761b460b4a67487b381b3b0736152653264b1b6716370))).map Grid.toRows)
private def box19941_27_gram162_run0 : Option (Grid 12) := box19941_27_gram162_run0Rows.map Grid.ofRows
private theorem box19941_27_gram162_run0_eq : (box19941_27_gram160_right.bind (run row19941Orientation.signs 32 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a674807361526052653264b150b140b1b6716370b6a761b460b4a67487b381b3b0736152653264b1b6716370)) = box19941_27_gram162_run0 := by decide +kernel

private def box19941_27_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram162_run0.bind (run row19941Orientation.signs 32 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b4))).map Grid.toRows)
private def box19941_27_gram162_run32 : Option (Grid 12) := box19941_27_gram162_run32Rows.map Grid.ofRows
private theorem box19941_27_gram162_run32_eq : (box19941_27_gram162_run0.bind (run row19941Orientation.signs 32 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b4)) = box19941_27_gram162_run32 := by decide +kernel

private def box19941_27_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram162_run32.bind (run row19941Orientation.signs 4 0x60b461526532b671))).map Grid.toRows)
private def box19941_27_gram162_run64 : Option (Grid 12) := box19941_27_gram162_run64Rows.map Grid.ofRows
private theorem box19941_27_gram162_run64_eq : (box19941_27_gram162_run32.bind (run row19941Orientation.signs 4 0x60b461526532b671)) = box19941_27_gram162_run64 := by decide +kernel

private theorem box19941_27_gram162_run : box19941_27_gram160_right.bind (run row19941Orientation.signs 68 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a674807361526052653264b150b140b1b6716370b6a761b460b4a67487b381b3b0736152653264b1b6716370) = box19941_27_gram162_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a674807361526052653264b150b140b1b6716370b6a761b460b4a67487b381b3b0736152653264b1b6716370 box19941_27_gram162_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b4 box19941_27_gram162_run32_eq (box19941_27_gram162_run64_eq))

private def box19941_27_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram162_run64 0 0 4 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram162_left : Option (Grid 12) := box19941_27_gram162_leftRows.map Grid.ofRows
private theorem box19941_27_gram162_left_eq : splitChild? row19941Orientation.signs box19941_27_gram162_run64 0 0 4 11 (67764750603253) false = box19941_27_gram162_left := by decide +kernel

private def box19941_27_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram162_run64 0 0 4 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram162_right : Option (Grid 12) := box19941_27_gram162_rightRows.map Grid.ofRows
private theorem box19941_27_gram162_right_eq : splitChild? row19941Orientation.signs box19941_27_gram162_run64 0 0 4 11 (67764750603253) true = box19941_27_gram162_right := by decide +kernel

private def box19941_27_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram162_left.bind (run row19941Orientation.signs 32 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b19781b67190416370723060b49184817361526532b671703184b0637071baa1b461b460b454b140b1))).map Grid.toRows)
private def box19941_27_gram163_run0 : Option (Grid 12) := box19941_27_gram163_run0Rows.map Grid.ofRows
private theorem box19941_27_gram163_run0_eq : (box19941_27_gram162_left.bind (run row19941Orientation.signs 32 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b19781b67190416370723060b49184817361526532b671703184b0637071baa1b461b460b454b140b1)) = box19941_27_gram163_run0 := by decide +kernel

private def box19941_27_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram163_run0.bind (run row19941Orientation.signs 32 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b054))).map Grid.toRows)
private def box19941_27_gram163_run32 : Option (Grid 12) := box19941_27_gram163_run32Rows.map Grid.ofRows
private theorem box19941_27_gram163_run32_eq : (box19941_27_gram163_run0.bind (run row19941Orientation.signs 32 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b054)) = box19941_27_gram163_run32 := by decide +kernel

private def box19941_27_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram163_run32.bind (run row19941Orientation.signs 4 0x9084807390629261))).map Grid.toRows)
private def box19941_27_gram163_run64 : Option (Grid 12) := box19941_27_gram163_run64Rows.map Grid.ofRows
private theorem box19941_27_gram163_run64_eq : (box19941_27_gram163_run32.bind (run row19941Orientation.signs 4 0x9084807390629261)) = box19941_27_gram163_run64 := by decide +kernel

private theorem box19941_27_gram163_run : box19941_27_gram162_left.bind (run row19941Orientation.signs 68 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b19781b67190416370723060b49184817361526532b671703184b0637071baa1b461b460b454b140b1) = box19941_27_gram163_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b19781b67190416370723060b49184817361526532b671703184b0637071baa1b461b460b454b140b1 box19941_27_gram163_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b054 box19941_27_gram163_run32_eq (box19941_27_gram163_run64_eq))

def box19941_27_gram163 : Tree 12 := .close 68 0x9084807390629261873184b0849092408130429661b460b48094908492749174b654b054906250626152653264b142b1b6a192719761726184b063b042b5b26561b460b4b654b05450626152653264b1b6a1637061b460b4b6546152653264b19781b67190416370723060b49184817361526532b671703184b0637071baa1b461b460b454b140b1
private theorem box19941_27_gram163_checked : box19941_27_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram163_run (by decide +kernel)

private def box19941_27_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram162_right.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1b671a671b74163b0321074bab6a761a721b5a675b26575b461b4b674a674b073653275b164b1b7a174a1b671b7417031637074ba71baa5b4a1b461b460b46152653264b154b140b1b6716370))).map Grid.toRows)
private def box19941_27_gram164_run0 : Option (Grid 12) := box19941_27_gram164_run0Rows.map Grid.ofRows
private theorem box19941_27_gram164_run0_eq : (box19941_27_gram162_right.bind (run row19941Orientation.signs 32 0x1053536265b1b6a1b671a671b74163b0321074bab6a761a721b5a675b26575b461b4b674a674b073653275b164b1b7a174a1b671b7417031637074ba71baa5b4a1b461b460b46152653264b154b140b1b6716370)) = box19941_27_gram164_run0 := by decide +kernel

private def box19941_27_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram164_run0.bind (run row19941Orientation.signs 10 0x1053536265b1b6a1b671a671b74163b0321074ba))).map Grid.toRows)
private def box19941_27_gram164_run32 : Option (Grid 12) := box19941_27_gram164_run32Rows.map Grid.ofRows
private theorem box19941_27_gram164_run32_eq : (box19941_27_gram164_run0.bind (run row19941Orientation.signs 10 0x1053536265b1b6a1b671a671b74163b0321074ba)) = box19941_27_gram164_run32 := by decide +kernel

private theorem box19941_27_gram164_run : box19941_27_gram162_right.bind (run row19941Orientation.signs 42 0x1053536265b1b6a1b671a671b74163b0321074bab6a761a721b5a675b26575b461b4b674a674b073653275b164b1b7a174a1b671b7417031637074ba71baa5b4a1b461b460b46152653264b154b140b1b6716370) = box19941_27_gram164_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x1053536265b1b6a1b671a671b74163b0321074bab6a761a721b5a675b26575b461b4b674a674b073653275b164b1b7a174a1b671b7417031637074ba71baa5b4a1b461b460b46152653264b154b140b1b6716370 box19941_27_gram164_run0_eq (box19941_27_gram164_run32_eq)

def box19941_27_gram164 : Tree 12 := .close 42 0x1053536265b1b6a1b671a671b74163b0321074bab6a761a721b5a675b26575b461b4b674a674b073653275b164b1b7a174a1b671b7417031637074ba71baa5b4a1b461b460b46152653264b154b140b1b6716370
private theorem box19941_27_gram164_checked : box19941_27_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram164_run (by decide +kernel)

def box19941_27_gram162 : Tree 12 := .split 68 0x60b461526532b671637061b460b461526532b671637060b461526532b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b6716370b6a761b460b4a674807361526052653264b150b140b1b6716370b6a761b460b4a67487b381b3b0736152653264b1b6716370 4 11 (67764750603253) box19941_27_gram163 box19941_27_gram164
private theorem box19941_27_gram162_checked : box19941_27_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram160_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram162_run box19941_27_gram162_left_eq box19941_27_gram162_right_eq box19941_27_gram163_checked box19941_27_gram164_checked

def box19941_27_gram160 : Tree 12 := .split 49 0xb6a760b4a6746152653264b1b6716370b6a761b460b4a6746152653264b1b671637060b461526532b671637060b461526532b6716370b6a760b4a6746152653264b1637061b460b4b6a7a67464b1b671b6a7a671703184b0612074ba71baa1b440b1 3 11 (-127581410908623) box19941_27_gram161 box19941_27_gram162
private theorem box19941_27_gram160_checked : box19941_27_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram154_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram160_run box19941_27_gram160_left_eq box19941_27_gram160_right_eq box19941_27_gram161_checked box19941_27_gram162_checked

def box19941_27_gram154 : Tree 12 := .split 10 0x6052b07370816571612087b3605250b1b731b031 4 11 (62116941193960) box19941_27_gram155 box19941_27_gram160
private theorem box19941_27_gram154_checked : box19941_27_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram154_run box19941_27_gram154_left_eq box19941_27_gram154_right_eq box19941_27_gram155_checked box19941_27_gram160_checked

private def box19941_27_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram153_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram165_run0 : Option (Grid 12) := box19941_27_gram165_run0Rows.map Grid.ofRows
private theorem box19941_27_gram165_run0_eq : (box19941_27_gram153_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram165_run0 := by decide +kernel

private theorem box19941_27_gram165_run : box19941_27_gram153_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram165_run0 :=
  box19941_27_gram165_run0_eq

def box19941_27_gram165 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram165_checked : box19941_27_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram153_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram165_run (by decide +kernel)

def box19941_27_gram153 : Tree 12 := .split 7 0xb0737081b34187b381b343b1b341 1 11 (84708178831131) box19941_27_gram154 box19941_27_gram165
private theorem box19941_27_gram153_checked : box19941_27_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram143_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram153_run box19941_27_gram153_left_eq box19941_27_gram153_right_eq box19941_27_gram154_checked box19941_27_gram165_checked

def box19941_27_gram143 : Tree 12 := .split 2 0xb731b031 4 11 (50821322375375) box19941_27_gram144 box19941_27_gram153
private theorem box19941_27_gram143_checked : box19941_27_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram143_run box19941_27_gram143_left_eq box19941_27_gram143_right_eq box19941_27_gram144_checked box19941_27_gram153_checked

private def box19941_27_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram142_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram166_run0 : Option (Grid 12) := box19941_27_gram166_run0Rows.map Grid.ofRows
private theorem box19941_27_gram166_run0_eq : (box19941_27_gram142_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram166_run0 := by decide +kernel

private theorem box19941_27_gram166_run : box19941_27_gram142_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram166_run0 :=
  box19941_27_gram166_run0_eq

def box19941_27_gram166 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram166_checked : box19941_27_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram142_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram166_run (by decide +kernel)

def box19941_27_gram142 : Tree 12 := .split 0 0x0 1 11 (96003797649717) box19941_27_gram143 box19941_27_gram166
theorem box19941_27_gram142_checked : box19941_27_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram141_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram142_run box19941_27_gram142_left_eq box19941_27_gram142_right_eq box19941_27_gram143_checked box19941_27_gram166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
