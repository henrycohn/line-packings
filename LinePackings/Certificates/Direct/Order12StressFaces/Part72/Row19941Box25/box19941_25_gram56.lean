module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram44_right.bind (run row19941Orientation.signs 1 0x42b5))).map Grid.toRows)
private def box19941_25_gram56_run0 : Option (Grid 12) := box19941_25_gram56_run0Rows.map Grid.ofRows
private theorem box19941_25_gram56_run0_eq : (box19941_25_gram44_right.bind (run row19941Orientation.signs 1 0x42b5)) = box19941_25_gram56_run0 := by decide +kernel

private theorem box19941_25_gram56_run : box19941_25_gram44_right.bind (run row19941Orientation.signs 1 0x42b5) = box19941_25_gram56_run0 :=
  box19941_25_gram56_run0_eq

private def box19941_25_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram56_run0 0 0 3 11 (-129203739988457) false).map Grid.toRows)
private def box19941_25_gram56_left : Option (Grid 12) := box19941_25_gram56_leftRows.map Grid.ofRows
private theorem box19941_25_gram56_left_eq : splitChild? row19941Orientation.signs box19941_25_gram56_run0 0 0 3 11 (-129203739988457) false = box19941_25_gram56_left := by decide +kernel

private def box19941_25_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram56_run0 0 0 3 11 (-129203739988457) true).map Grid.toRows)
private def box19941_25_gram56_right : Option (Grid 12) := box19941_25_gram56_rightRows.map Grid.ofRows
private theorem box19941_25_gram56_right_eq : splitChild? row19941Orientation.signs box19941_25_gram56_run0 0 0 3 11 (-129203739988457) true = box19941_25_gram56_right := by decide +kernel

private def box19941_25_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram56_left.bind (run row19941Orientation.signs 8 0x43b040b1b031b073708393b887b3b731))).map Grid.toRows)
private def box19941_25_gram57_run0 : Option (Grid 12) := box19941_25_gram57_run0Rows.map Grid.ofRows
private theorem box19941_25_gram57_run0_eq : (box19941_25_gram56_left.bind (run row19941Orientation.signs 8 0x43b040b1b031b073708393b887b3b731)) = box19941_25_gram57_run0 := by decide +kernel

private theorem box19941_25_gram57_run : box19941_25_gram56_left.bind (run row19941Orientation.signs 8 0x43b040b1b031b073708393b887b3b731) = box19941_25_gram57_run0 :=
  box19941_25_gram57_run0_eq

private def box19941_25_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram57_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram57_left : Option (Grid 12) := box19941_25_gram57_leftRows.map Grid.ofRows
private theorem box19941_25_gram57_left_eq : splitChild? row19941Orientation.signs box19941_25_gram57_run0 0 0 1 11 (38475957199675) false = box19941_25_gram57_left := by decide +kernel

private def box19941_25_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram57_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram57_right : Option (Grid 12) := box19941_25_gram57_rightRows.map Grid.ofRows
private theorem box19941_25_gram57_right_eq : splitChild? row19941Orientation.signs box19941_25_gram57_run0 0 0 1 11 (38475957199675) true = box19941_25_gram57_right := by decide +kernel

private def box19941_25_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram57_left.bind (run row19941Orientation.signs 17 0x61b063b1b67161b0b67161b0b67161b081b3b65242b140b1b671b251b731b03181b0))).map Grid.toRows)
private def box19941_25_gram58_run0 : Option (Grid 12) := box19941_25_gram58_run0Rows.map Grid.ofRows
private theorem box19941_25_gram58_run0_eq : (box19941_25_gram57_left.bind (run row19941Orientation.signs 17 0x61b063b1b67161b0b67161b0b67161b081b3b65242b140b1b671b251b731b03181b0)) = box19941_25_gram58_run0 := by decide +kernel

private theorem box19941_25_gram58_run : box19941_25_gram57_left.bind (run row19941Orientation.signs 17 0x61b063b1b67161b0b67161b0b67161b081b3b65242b140b1b671b251b731b03181b0) = box19941_25_gram58_run0 :=
  box19941_25_gram58_run0_eq

private def box19941_25_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram58_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram58_left : Option (Grid 12) := box19941_25_gram58_leftRows.map Grid.ofRows
private theorem box19941_25_gram58_left_eq : splitChild? row19941Orientation.signs box19941_25_gram58_run0 0 0 4 11 (61157902896870) false = box19941_25_gram58_left := by decide +kernel

private def box19941_25_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram58_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram58_right : Option (Grid 12) := box19941_25_gram58_rightRows.map Grid.ofRows
private theorem box19941_25_gram58_right_eq : splitChild? row19941Orientation.signs box19941_25_gram58_run0 0 0 4 11 (61157902896870) true = box19941_25_gram58_right := by decide +kernel

private def box19941_25_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram58_left.bind (run row19941Orientation.signs 4 0xa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_25_gram59_run0 : Option (Grid 12) := box19941_25_gram59_run0Rows.map Grid.ofRows
private theorem box19941_25_gram59_run0_eq : (box19941_25_gram58_left.bind (run row19941Orientation.signs 4 0xa5b4a1b454b140b1)) = box19941_25_gram59_run0 := by decide +kernel

private theorem box19941_25_gram59_run : box19941_25_gram58_left.bind (run row19941Orientation.signs 4 0xa5b4a1b454b140b1) = box19941_25_gram59_run0 :=
  box19941_25_gram59_run0_eq

private def box19941_25_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram59_run0 0 0 3 11 (-134874226412756) false).map Grid.toRows)
private def box19941_25_gram59_left : Option (Grid 12) := box19941_25_gram59_leftRows.map Grid.ofRows
private theorem box19941_25_gram59_left_eq : splitChild? row19941Orientation.signs box19941_25_gram59_run0 0 0 3 11 (-134874226412756) false = box19941_25_gram59_left := by decide +kernel

private def box19941_25_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram59_run0 0 0 3 11 (-134874226412756) true).map Grid.toRows)
private def box19941_25_gram59_right : Option (Grid 12) := box19941_25_gram59_rightRows.map Grid.ofRows
private theorem box19941_25_gram59_right_eq : splitChild? row19941Orientation.signs box19941_25_gram59_run0 0 0 3 11 (-134874226412756) true = box19941_25_gram59_right := by decide +kernel

private def box19941_25_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram59_left.bind (run row19941Orientation.signs 32 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1b7a1b671b251213075ba93b887b371b342536153b943924363b1b7a19031803164b061b0324050b49384918484b381b3b7a34253a3b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram60_run0 : Option (Grid 12) := box19941_25_gram60_run0Rows.map Grid.ofRows
private theorem box19941_25_gram60_run0_eq : (box19941_25_gram59_left.bind (run row19941Orientation.signs 32 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1b7a1b671b251213075ba93b887b371b342536153b943924363b1b7a19031803164b061b0324050b49384918484b381b3b7a34253a3b143b140b1b671b731b031)) = box19941_25_gram60_run0 := by decide +kernel

private def box19941_25_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram60_run0.bind (run row19941Orientation.signs 27 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1))).map Grid.toRows)
private def box19941_25_gram60_run32 : Option (Grid 12) := box19941_25_gram60_run32Rows.map Grid.ofRows
private theorem box19941_25_gram60_run32_eq : (box19941_25_gram60_run0.bind (run row19941Orientation.signs 27 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1)) = box19941_25_gram60_run32 := by decide +kernel

private theorem box19941_25_gram60_run : box19941_25_gram59_left.bind (run row19941Orientation.signs 59 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1b7a1b671b251213075ba93b887b371b342536153b943924363b1b7a19031803164b061b0324050b49384918484b381b3b7a34253a3b143b140b1b671b731b031) = box19941_25_gram60_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1b7a1b671b251213075ba93b887b371b342536153b943924363b1b7a19031803164b061b0324050b49384918484b381b3b7a34253a3b143b140b1b671b731b031 box19941_25_gram60_run0_eq (box19941_25_gram60_run32_eq)

def box19941_25_gram60 : Tree 12 := .close 59 0x4098907697658094609497b3954390629532653270b1b7a1b98075ba93b8637560947183b94395439243904390626052653242b160b1b7a1b671b251213075ba93b887b371b342536153b943924363b1b7a19031803164b061b0324050b49384918484b381b3b7a34253a3b143b140b1b671b731b031
private theorem box19941_25_gram60_checked : box19941_25_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram59_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram60_run (by decide +kernel)

private def box19941_25_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram59_right.bind (run row19941Orientation.signs 26 0x8094906260949243904390626032324093b8b94392436052653242b19031803164b0324050b49384918484b381b3425343b1b031))).map Grid.toRows)
private def box19941_25_gram61_run0 : Option (Grid 12) := box19941_25_gram61_run0Rows.map Grid.ofRows
private theorem box19941_25_gram61_run0_eq : (box19941_25_gram59_right.bind (run row19941Orientation.signs 26 0x8094906260949243904390626032324093b8b94392436052653242b19031803164b0324050b49384918484b381b3425343b1b031)) = box19941_25_gram61_run0 := by decide +kernel

private theorem box19941_25_gram61_run : box19941_25_gram59_right.bind (run row19941Orientation.signs 26 0x8094906260949243904390626032324093b8b94392436052653242b19031803164b0324050b49384918484b381b3425343b1b031) = box19941_25_gram61_run0 :=
  box19941_25_gram61_run0_eq

def box19941_25_gram61 : Tree 12 := .close 26 0x8094906260949243904390626032324093b8b94392436052653242b19031803164b0324050b49384918484b381b3425343b1b031
private theorem box19941_25_gram61_checked : box19941_25_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram59_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram61_run (by decide +kernel)

def box19941_25_gram59 : Tree 12 := .split 4 0xa5b4a1b454b140b1 3 11 (-134874226412756) box19941_25_gram60 box19941_25_gram61
private theorem box19941_25_gram59_checked : box19941_25_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram59_run box19941_25_gram59_left_eq box19941_25_gram59_right_eq box19941_25_gram60_checked box19941_25_gram61_checked

private def box19941_25_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram58_right.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1b7a1b67164b061b0b2403240213075ba617575b450b4b67487b371b3b0734253215365326032a5b174b170b1b7a1b671324074ba71baa1b4425354b143b164b0))).map Grid.toRows)
private def box19941_25_gram62_run0 : Option (Grid 12) := box19941_25_gram62_run0Rows.map Grid.ofRows
private theorem box19941_25_gram62_run0_eq : (box19941_25_gram58_right.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1b7a1b67164b061b0b2403240213075ba617575b450b4b67487b371b3b0734253215365326032a5b174b170b1b7a1b671324074ba71baa1b4425354b143b164b0)) = box19941_25_gram62_run0 := by decide +kernel

private def box19941_25_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram62_run0.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1))).map Grid.toRows)
private def box19941_25_gram62_run32 : Option (Grid 12) := box19941_25_gram62_run32Rows.map Grid.ofRows
private theorem box19941_25_gram62_run32_eq : (box19941_25_gram62_run0.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1)) = box19941_25_gram62_run32 := by decide +kernel

private def box19941_25_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram62_run32.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321535362))).map Grid.toRows)
private def box19941_25_gram62_run64 : Option (Grid 12) := box19941_25_gram62_run64Rows.map Grid.ofRows
private theorem box19941_25_gram62_run64_eq : (box19941_25_gram62_run32.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321535362)) = box19941_25_gram62_run64 := by decide +kernel

private def box19941_25_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram62_run64.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173))).map Grid.toRows)
private def box19941_25_gram62_run96 : Option (Grid 12) := box19941_25_gram62_run96Rows.map Grid.ofRows
private theorem box19941_25_gram62_run96_eq : (box19941_25_gram62_run64.bind (run row19941Orientation.signs 32 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173)) = box19941_25_gram62_run96 := by decide +kernel

private def box19941_25_gram62_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram62_run96.bind (run row19941Orientation.signs 26 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541))).map Grid.toRows)
private def box19941_25_gram62_run128 : Option (Grid 12) := box19941_25_gram62_run128Rows.map Grid.ofRows
private theorem box19941_25_gram62_run128_eq : (box19941_25_gram62_run96.bind (run row19941Orientation.signs 26 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541)) = box19941_25_gram62_run128 := by decide +kernel

private theorem box19941_25_gram62_run : box19941_25_gram58_right.bind (run row19941Orientation.signs 154 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1b7a1b67164b061b0b2403240213075ba617575b450b4b67487b371b3b0734253215365326032a5b174b170b1b7a1b671324074ba71baa1b4425354b143b164b0) = box19941_25_gram62_run128 :=
  run_from_eq row19941Orientation.signs 32 122 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1b7a1b67164b061b0b2403240213075ba617575b450b4b67487b371b3b0734253215365326032a5b174b170b1b7a1b671324074ba71baa1b4425354b143b164b0 box19941_25_gram62_run0_eq (run_from_eq row19941Orientation.signs 32 90 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1 box19941_25_gram62_run32_eq (run_from_eq row19941Orientation.signs 32 58 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321535362 box19941_25_gram62_run64_eq (run_from_eq row19941Orientation.signs 32 26 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173 box19941_25_gram62_run96_eq (box19941_25_gram62_run128_eq))))

def box19941_25_gram62 : Tree 12 := .close 154 0x649364b163b1b671b64093b864988496867561b460b48694b974b674976487b371b3b07361526052653274b164b1b7a1b6718541753184b032402130649886756375617550b4869471b38173425353626152653242b185417531803184b064b0b2403240213075ba649886756375869487b38173b0734253215353626052653242b160b140b1b7a1b67185417531803184b064b061b0b2403240213075ba6375617550b4b67487b371b38173b0734253215353626052653274b142b160b140b1b7a1b671803164b061b0b2403240213075ba6375617550b4b67487b371b38173b073425321536052653274b163b142b160b140b1b7a1b67164b061b0b2403240213075ba617575b450b4b67487b371b3b0734253215365326032a5b174b170b1b7a1b671324074ba71baa1b4425354b143b164b0
private theorem box19941_25_gram62_checked : box19941_25_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram62_run (by decide +kernel)

def box19941_25_gram58 : Tree 12 := .split 17 0x61b063b1b67161b0b67161b0b67161b081b3b65242b140b1b671b251b731b03181b0 4 11 (61157902896870) box19941_25_gram59 box19941_25_gram62
private theorem box19941_25_gram58_checked : box19941_25_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram58_run box19941_25_gram58_left_eq box19941_25_gram58_right_eq box19941_25_gram59_checked box19941_25_gram62_checked

private def box19941_25_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram57_right.bind (run row19941Orientation.signs 24 0xb67161b0215385b1b6715341803161b081b3605243b1657143b081b061b071baa1b450b4b65254b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram63_run0 : Option (Grid 12) := box19941_25_gram63_run0Rows.map Grid.ofRows
private theorem box19941_25_gram63_run0_eq : (box19941_25_gram57_right.bind (run row19941Orientation.signs 24 0xb67161b0215385b1b6715341803161b081b3605243b1657143b081b061b071baa1b450b4b65254b140b1b671b731b031)) = box19941_25_gram63_run0 := by decide +kernel

private theorem box19941_25_gram63_run : box19941_25_gram57_right.bind (run row19941Orientation.signs 24 0xb67161b0215385b1b6715341803161b081b3605243b1657143b081b061b071baa1b450b4b65254b140b1b671b731b031) = box19941_25_gram63_run0 :=
  box19941_25_gram63_run0_eq

private def box19941_25_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram63_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram63_left : Option (Grid 12) := box19941_25_gram63_leftRows.map Grid.ofRows
private theorem box19941_25_gram63_left_eq : splitChild? row19941Orientation.signs box19941_25_gram63_run0 0 0 4 11 (61157902896870) false = box19941_25_gram63_left := by decide +kernel

private def box19941_25_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram63_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram63_right : Option (Grid 12) := box19941_25_gram63_rightRows.map Grid.ofRows
private theorem box19941_25_gram63_right_eq : splitChild? row19941Orientation.signs box19941_25_gram63_run0 0 0 4 11 (61157902896870) true = box19941_25_gram63_right := by decide +kernel

private def box19941_25_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram63_left.bind (run row19941Orientation.signs 32 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351904164b061b0b68061b4869491849243b6526052653250b1b67184b064b061b0321071ba42b5a1b460b450b44253215354b143b140b16351b25164b021303210))).map Grid.toRows)
private def box19941_25_gram64_run0 : Option (Grid 12) := box19941_25_gram64_run0Rows.map Grid.ofRows
private theorem box19941_25_gram64_run0_eq : (box19941_25_gram63_left.bind (run row19941Orientation.signs 32 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351904164b061b0b68061b4869491849243b6526052653250b1b67184b064b061b0321071ba42b5a1b460b450b44253215354b143b140b16351b25164b021303210)) = box19941_25_gram64_run0 := by decide +kernel

private def box19941_25_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram64_run0.bind (run row19941Orientation.signs 32 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351))).map Grid.toRows)
private def box19941_25_gram64_run32 : Option (Grid 12) := box19941_25_gram64_run32Rows.map Grid.ofRows
private theorem box19941_25_gram64_run32_eq : (box19941_25_gram64_run0.bind (run row19941Orientation.signs 32 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351)) = box19941_25_gram64_run32 := by decide +kernel

private def box19941_25_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram64_run32.bind (run row19941Orientation.signs 1 0x9062))).map Grid.toRows)
private def box19941_25_gram64_run64 : Option (Grid 12) := box19941_25_gram64_run64Rows.map Grid.ofRows
private theorem box19941_25_gram64_run64_eq : (box19941_25_gram64_run32.bind (run row19941Orientation.signs 1 0x9062)) = box19941_25_gram64_run64 := by decide +kernel

private theorem box19941_25_gram64_run : box19941_25_gram63_left.bind (run row19941Orientation.signs 65 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351904164b061b0b68061b4869491849243b6526052653250b1b67184b064b061b0321071ba42b5a1b460b450b44253215354b143b140b16351b25164b021303210) = box19941_25_gram64_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351904164b061b0b68061b4869491849243b6526052653250b1b67184b064b061b0321071ba42b5a1b460b450b44253215354b143b140b16351b25164b021303210 box19941_25_gram64_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351 box19941_25_gram64_run32_eq (box19941_25_gram64_run64_eq))

def box19941_25_gram64 : Tree 12 := .close 65 0x90626052653260b1b6a1a671635161b0b690b98061b4b054924390439062506260b19031b68093b861b4869464b08490b680b940869490626052653260b1b6716351904164b061b0b68061b4869491849243b6526052653250b1b67184b064b061b0321071ba42b5a1b460b450b44253215354b143b140b16351b25164b021303210
private theorem box19941_25_gram64_checked : box19941_25_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram64_run (by decide +kernel)

private def box19941_25_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram63_right.bind (run row19941Orientation.signs 32 0x409884b790b790769785976575b460b4b974b6749574976487b3b0736052653274b150b1b7a1b6719541703175ba74ba71baa5b4a1b450b454b1635164b061b0))).map Grid.toRows)
private def box19941_25_gram65_run0 : Option (Grid 12) := box19941_25_gram65_run0Rows.map Grid.ofRows
private theorem box19941_25_gram65_run0_eq : (box19941_25_gram63_right.bind (run row19941Orientation.signs 32 0x409884b790b790769785976575b460b4b974b6749574976487b3b0736052653274b150b1b7a1b6719541703175ba74ba71baa5b4a1b450b454b1635164b061b0)) = box19941_25_gram65_run0 := by decide +kernel

private theorem box19941_25_gram65_run : box19941_25_gram63_right.bind (run row19941Orientation.signs 32 0x409884b790b790769785976575b460b4b974b6749574976487b3b0736052653274b150b1b7a1b6719541703175ba74ba71baa5b4a1b450b454b1635164b061b0) = box19941_25_gram65_run0 :=
  box19941_25_gram65_run0_eq

def box19941_25_gram65 : Tree 12 := .close 32 0x409884b790b790769785976575b460b4b974b6749574976487b3b0736052653274b150b1b7a1b6719541703175ba74ba71baa5b4a1b450b454b1635164b061b0
private theorem box19941_25_gram65_checked : box19941_25_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram65_run (by decide +kernel)

def box19941_25_gram63 : Tree 12 := .split 24 0xb67161b0215385b1b6715341803161b081b3605243b1657143b081b061b071baa1b450b4b65254b140b1b671b731b031 4 11 (61157902896870) box19941_25_gram64 box19941_25_gram65
private theorem box19941_25_gram63_checked : box19941_25_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram63_run box19941_25_gram63_left_eq box19941_25_gram63_right_eq box19941_25_gram64_checked box19941_25_gram65_checked

def box19941_25_gram57 : Tree 12 := .split 8 0x43b040b1b031b073708393b887b3b731 1 11 (38475957199675) box19941_25_gram58 box19941_25_gram63
private theorem box19941_25_gram57_checked : box19941_25_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram57_run box19941_25_gram57_left_eq box19941_25_gram57_right_eq box19941_25_gram58_checked box19941_25_gram63_checked

private def box19941_25_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram56_right.bind (run row19941Orientation.signs 4 0x43b081b040b1b031))).map Grid.toRows)
private def box19941_25_gram66_run0 : Option (Grid 12) := box19941_25_gram66_run0Rows.map Grid.ofRows
private theorem box19941_25_gram66_run0_eq : (box19941_25_gram56_right.bind (run row19941Orientation.signs 4 0x43b081b040b1b031)) = box19941_25_gram66_run0 := by decide +kernel

private theorem box19941_25_gram66_run : box19941_25_gram56_right.bind (run row19941Orientation.signs 4 0x43b081b040b1b031) = box19941_25_gram66_run0 :=
  box19941_25_gram66_run0_eq

private def box19941_25_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram66_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram66_left : Option (Grid 12) := box19941_25_gram66_leftRows.map Grid.ofRows
private theorem box19941_25_gram66_left_eq : splitChild? row19941Orientation.signs box19941_25_gram66_run0 0 0 1 11 (38475957199675) false = box19941_25_gram66_left := by decide +kernel

private def box19941_25_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram66_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram66_right : Option (Grid 12) := box19941_25_gram66_rightRows.map Grid.ofRows
private theorem box19941_25_gram66_right_eq : splitChild? row19941Orientation.signs box19941_25_gram66_run0 0 0 1 11 (38475957199675) true = box19941_25_gram66_right := by decide +kernel

private def box19941_25_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram66_left.bind (run row19941Orientation.signs 14 0x657161b06153b671b652803161b0b21081b3b652b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram67_run0 : Option (Grid 12) := box19941_25_gram67_run0Rows.map Grid.ofRows
private theorem box19941_25_gram67_run0_eq : (box19941_25_gram66_left.bind (run row19941Orientation.signs 14 0x657161b06153b671b652803161b0b21081b3b652b671b251b731b031)) = box19941_25_gram67_run0 := by decide +kernel

private theorem box19941_25_gram67_run : box19941_25_gram66_left.bind (run row19941Orientation.signs 14 0x657161b06153b671b652803161b0b21081b3b652b671b251b731b031) = box19941_25_gram67_run0 :=
  box19941_25_gram67_run0_eq

private def box19941_25_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram67_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram67_left : Option (Grid 12) := box19941_25_gram67_leftRows.map Grid.ofRows
private theorem box19941_25_gram67_left_eq : splitChild? row19941Orientation.signs box19941_25_gram67_run0 0 0 4 11 (61157902896870) false = box19941_25_gram67_left := by decide +kernel

private def box19941_25_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram67_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram67_right : Option (Grid 12) := box19941_25_gram67_rightRows.map Grid.ofRows
private theorem box19941_25_gram67_right_eq : splitChild? row19941Orientation.signs box19941_25_gram67_run0 0 0 4 11 (61157902896870) true = box19941_25_gram67_right := by decide +kernel

private def box19941_25_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram67_left.bind (run row19941Orientation.signs 32 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b67164b061b03240213093b890834253b94392436052603242b1b67161b032402130652093b84253b943605260325341324050b4938484b3425354b143b142b140b1))).map Grid.toRows)
private def box19941_25_gram68_run0 : Option (Grid 12) := box19941_25_gram68_run0Rows.map Grid.ofRows
private theorem box19941_25_gram68_run0_eq : (box19941_25_gram67_left.bind (run row19941Orientation.signs 32 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b67164b061b03240213093b890834253b94392436052603242b1b67161b032402130652093b84253b943605260325341324050b4938484b3425354b143b142b140b1)) = box19941_25_gram68_run0 := by decide +kernel

private def box19941_25_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram68_run0.bind (run row19941Orientation.signs 25 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b671))).map Grid.toRows)
private def box19941_25_gram68_run32 : Option (Grid 12) := box19941_25_gram68_run32Rows.map Grid.ofRows
private theorem box19941_25_gram68_run32_eq : (box19941_25_gram68_run0.bind (run row19941Orientation.signs 25 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b671)) = box19941_25_gram68_run32 := by decide +kernel

private theorem box19941_25_gram68_run : box19941_25_gram67_left.bind (run row19941Orientation.signs 57 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b67164b061b03240213093b890834253b94392436052603242b1b67161b032402130652093b84253b943605260325341324050b4938484b3425354b143b142b140b1) = box19941_25_gram68_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b67164b061b03240213093b890834253b94392436052603242b1b67161b032402130652093b84253b943605260325341324050b4938484b3425354b143b142b140b1 box19941_25_gram68_run0_eq (box19941_25_gram68_run32_eq)

def box19941_25_gram68 : Tree 12 := .close 57 0x809484b3409380439062849043909260934093b86094b94392439043906264b093b86094b943924390439062603242b1b67164b061b03240213093b890834253b94392436052603242b1b67161b032402130652093b84253b943605260325341324050b4938484b3425354b143b142b140b1
private theorem box19941_25_gram68_checked : box19941_25_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram68_run (by decide +kernel)

private def box19941_25_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram67_right.bind (run row19941Orientation.signs 9 0xa5b195413240a1b491b4425354b143b140b1))).map Grid.toRows)
private def box19941_25_gram69_run0 : Option (Grid 12) := box19941_25_gram69_run0Rows.map Grid.ofRows
private theorem box19941_25_gram69_run0_eq : (box19941_25_gram67_right.bind (run row19941Orientation.signs 9 0xa5b195413240a1b491b4425354b143b140b1)) = box19941_25_gram69_run0 := by decide +kernel

private theorem box19941_25_gram69_run : box19941_25_gram67_right.bind (run row19941Orientation.signs 9 0xa5b195413240a1b491b4425354b143b140b1) = box19941_25_gram69_run0 :=
  box19941_25_gram69_run0_eq

private def box19941_25_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram69_run0 0 0 3 11 (-123533253564158) false).map Grid.toRows)
private def box19941_25_gram69_left : Option (Grid 12) := box19941_25_gram69_leftRows.map Grid.ofRows
private theorem box19941_25_gram69_left_eq : splitChild? row19941Orientation.signs box19941_25_gram69_run0 0 0 3 11 (-123533253564158) false = box19941_25_gram69_left := by decide +kernel

private def box19941_25_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram69_run0 0 0 3 11 (-123533253564158) true).map Grid.toRows)
private def box19941_25_gram69_right : Option (Grid 12) := box19941_25_gram69_rightRows.map Grid.ofRows
private theorem box19941_25_gram69_right_eq : splitChild? row19941Orientation.signs box19941_25_gram69_run0 0 0 3 11 (-123533253564158) true = box19941_25_gram69_right := by decide +kernel

private def box19941_25_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram69_left.bind (run row19941Orientation.signs 32 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b032402130b21075ba93b871b342532153b943924353626052b7a1b67185419031803161b0324050b49384918484b381b3653263b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram70_run0 : Option (Grid 12) := box19941_25_gram70_run0Rows.map Grid.ofRows
private theorem box19941_25_gram70_run0_eq : (box19941_25_gram69_left.bind (run row19941Orientation.signs 32 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b032402130b21075ba93b871b342532153b943924353626052b7a1b67185419031803161b0324050b49384918484b381b3653263b143b142b140b1b671b731b031)) = box19941_25_gram70_run0 := by decide +kernel

private def box19941_25_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram70_run0.bind (run row19941Orientation.signs 17 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b0))).map Grid.toRows)
private def box19941_25_gram70_run32 : Option (Grid 12) := box19941_25_gram70_run32Rows.map Grid.ofRows
private theorem box19941_25_gram70_run32_eq : (box19941_25_gram70_run0.bind (run row19941Orientation.signs 17 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b0)) = box19941_25_gram70_run32 := by decide +kernel

private theorem box19941_25_gram70_run : box19941_25_gram69_left.bind (run row19941Orientation.signs 49 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b032402130b21075ba93b871b342532153b943924353626052b7a1b67185419031803161b0324050b49384918484b381b3653263b143b142b140b1b671b731b031) = box19941_25_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b032402130b21075ba93b871b342532153b943924353626052b7a1b67185419031803161b0324050b49384918484b381b3653263b143b142b140b1b671b731b031 box19941_25_gram70_run0_eq (box19941_25_gram70_run32_eq)

def box19941_25_gram70 : Tree 12 := .close 49 0x8094906292769785609487b395439243904353629062603272b142b1b7a1753164b032402130b21075ba93b871b342532153b943924353626052b7a1b67185419031803161b0324050b49384918484b381b3653263b143b142b140b1b671b731b031
private theorem box19941_25_gram70_checked : box19941_25_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram70_run (by decide +kernel)

private def box19941_25_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram69_right.bind (run row19941Orientation.signs 32 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba93b871b3b2532153b9439243536260526532b7a1b941854153415041903142b021b032406320b21050b49384918484b381b34253215343b142b140b1b0312130))).map Grid.toRows)
private def box19941_25_gram71_run0 : Option (Grid 12) := box19941_25_gram71_run0Rows.map Grid.ofRows
private theorem box19941_25_gram71_run0_eq : (box19941_25_gram69_right.bind (run row19941Orientation.signs 32 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba93b871b3b2532153b9439243536260526532b7a1b941854153415041903142b021b032406320b21050b49384918484b381b34253215343b142b140b1b0312130)) = box19941_25_gram71_run0 := by decide +kernel

private def box19941_25_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram71_run0.bind (run row19941Orientation.signs 23 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba))).map Grid.toRows)
private def box19941_25_gram71_run32 : Option (Grid 12) := box19941_25_gram71_run32Rows.map Grid.ofRows
private theorem box19941_25_gram71_run32_eq : (box19941_25_gram71_run0.bind (run row19941Orientation.signs 23 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba)) = box19941_25_gram71_run32 := by decide +kernel

private theorem box19941_25_gram71_run : box19941_25_gram69_right.bind (run row19941Orientation.signs 55 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba93b871b3b2532153b9439243536260526532b7a1b941854153415041903142b021b032406320b21050b49384918484b381b34253215343b142b140b1b0312130) = box19941_25_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba93b871b3b2532153b9439243536260526532b7a1b941854153415041903142b021b032406320b21050b49384918484b381b34253215343b142b140b1b0312130 box19941_25_gram71_run0_eq (box19941_25_gram71_run32_eq)

def box19941_25_gram71 : Tree 12 := .close 55 0x9043906293b892769785609487b3b94395439243904353629062603272b142b1b7a17531543164306320321075ba93b871b3b2532153b9439243536260526532b7a1b941854153415041903142b021b032406320b21050b49384918484b381b34253215343b142b140b1b0312130
private theorem box19941_25_gram71_checked : box19941_25_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram71_run (by decide +kernel)

def box19941_25_gram69 : Tree 12 := .split 9 0xa5b195413240a1b491b4425354b143b140b1 3 11 (-123533253564158) box19941_25_gram70 box19941_25_gram71
private theorem box19941_25_gram69_checked : box19941_25_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram69_run box19941_25_gram69_left_eq box19941_25_gram69_right_eq box19941_25_gram70_checked box19941_25_gram71_checked

def box19941_25_gram67 : Tree 12 := .split 14 0x657161b06153b671b652803161b0b21081b3b652b671b251b731b031 4 11 (61157902896870) box19941_25_gram68 box19941_25_gram69
private theorem box19941_25_gram67_checked : box19941_25_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram67_run box19941_25_gram67_left_eq box19941_25_gram67_right_eq box19941_25_gram68_checked box19941_25_gram69_checked

private def box19941_25_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram66_right.bind (run row19941Orientation.signs 32 0x8460864064306498849686946052653263b160b186b064b061b0b6406153b65260526532b671635184b064b061b06052653250b1b6715341803161b06520b21050b481b3b65254b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_25_gram72_run0 : Option (Grid 12) := box19941_25_gram72_run0Rows.map Grid.ofRows
private theorem box19941_25_gram72_run0_eq : (box19941_25_gram66_right.bind (run row19941Orientation.signs 32 0x8460864064306498849686946052653263b160b186b064b061b0b6406153b65260526532b671635184b064b061b06052653250b1b6715341803161b06520b21050b481b3b65254b143b140b1b671b051b731b031)) = box19941_25_gram72_run0 := by decide +kernel

private def box19941_25_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram72_run0.bind (run row19941Orientation.signs 10 0x8460864064306498849686946052653263b160b1))).map Grid.toRows)
private def box19941_25_gram72_run32 : Option (Grid 12) := box19941_25_gram72_run32Rows.map Grid.ofRows
private theorem box19941_25_gram72_run32_eq : (box19941_25_gram72_run0.bind (run row19941Orientation.signs 10 0x8460864064306498849686946052653263b160b1)) = box19941_25_gram72_run32 := by decide +kernel

private theorem box19941_25_gram72_run : box19941_25_gram66_right.bind (run row19941Orientation.signs 42 0x8460864064306498849686946052653263b160b186b064b061b0b6406153b65260526532b671635184b064b061b06052653250b1b6715341803161b06520b21050b481b3b65254b143b140b1b671b051b731b031) = box19941_25_gram72_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x8460864064306498849686946052653263b160b186b064b061b0b6406153b65260526532b671635184b064b061b06052653250b1b6715341803161b06520b21050b481b3b65254b143b140b1b671b051b731b031 box19941_25_gram72_run0_eq (box19941_25_gram72_run32_eq)

def box19941_25_gram72 : Tree 12 := .close 42 0x8460864064306498849686946052653263b160b186b064b061b0b6406153b65260526532b671635184b064b061b06052653250b1b6715341803161b06520b21050b481b3b65254b143b140b1b671b051b731b031
private theorem box19941_25_gram72_checked : box19941_25_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram72_run (by decide +kernel)

def box19941_25_gram66 : Tree 12 := .split 4 0x43b081b040b1b031 1 11 (38475957199675) box19941_25_gram67 box19941_25_gram72
private theorem box19941_25_gram66_checked : box19941_25_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram56_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram66_run box19941_25_gram66_left_eq box19941_25_gram66_right_eq box19941_25_gram67_checked box19941_25_gram72_checked

def box19941_25_gram56 : Tree 12 := .split 1 0x42b5 3 11 (-129203739988457) box19941_25_gram57 box19941_25_gram66
theorem box19941_25_gram56_checked : box19941_25_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram44_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram56_run box19941_25_gram56_left_eq box19941_25_gram56_right_eq box19941_25_gram57_checked box19941_25_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
