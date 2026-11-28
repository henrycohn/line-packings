module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18973 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18973_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18973Pattern row18973Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18973_7_start : Option (Grid 12) := box18973_7_startRows.map Grid.ofRows
private theorem box18973_7_start_eq : (some (angleStart row18973Pattern row18973Cuts (209329421742506, 209698857649439))) = box18973_7_start := by decide +kernel

private def box18973_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_7_start.bind (run row18973Orientation.signs 32 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210a1b995a7ba97a19791b471b4619461737653215374b1ba71b971b4712130321091b7a197648775b491b471b4b174215387b1b971b47154713260814021303210))).map Grid.toRows)
private def box18973_7_gram0_run0 : Option (Grid 12) := box18973_7_gram0_run0Rows.map Grid.ofRows
private theorem box18973_7_gram0_run0_eq : (box18973_7_start.bind (run row18973Orientation.signs 32 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210a1b995a7ba97a19791b471b4619461737653215374b1ba71b971b4712130321091b7a197648775b491b471b4b174215387b1b971b47154713260814021303210)) = box18973_7_gram0_run0 := by decide +kernel

private def box18973_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_7_gram0_run0.bind (run row18973Orientation.signs 32 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210))).map Grid.toRows)
private def box18973_7_gram0_run32 : Option (Grid 12) := box18973_7_gram0_run32Rows.map Grid.ofRows
private theorem box18973_7_gram0_run32_eq : (box18973_7_gram0_run0.bind (run row18973Orientation.signs 32 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210)) = box18973_7_gram0_run32 := by decide +kernel

private def box18973_7_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18973_7_gram0_run32.bind (run row18973Orientation.signs 16 0x3120219661a5a165619492a39263a1626152a632653265919361a26121303210))).map Grid.toRows)
private def box18973_7_gram0_run64 : Option (Grid 12) := box18973_7_gram0_run64Rows.map Grid.ofRows
private theorem box18973_7_gram0_run64_eq : (box18973_7_gram0_run32.bind (run row18973Orientation.signs 16 0x3120219661a5a165619492a39263a1626152a632653265919361a26121303210)) = box18973_7_gram0_run64 := by decide +kernel

private theorem box18973_7_gram0_run : box18973_7_start.bind (run row18973Orientation.signs 80 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210a1b995a7ba97a19791b471b4619461737653215374b1ba71b971b4712130321091b7a197648775b491b471b4b174215387b1b971b47154713260814021303210) = box18973_7_gram0_run64 :=
  run_from_eq row18973Orientation.signs 32 48 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210a1b995a7ba97a19791b471b4619461737653215374b1ba71b971b4712130321091b7a197648775b491b471b4b174215387b1b971b47154713260814021303210 box18973_7_gram0_run0_eq (run_from_eq row18973Orientation.signs 32 16 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210 box18973_7_gram0_run32_eq (box18973_7_gram0_run64_eq))

def box18973_7_gram0 : Tree 12 := .close 80 0x3120219661a5a165619492a39263a1626152a632653265919361a2612130321095baa1b9a3b793b7ba97b39721a6a16591b4619461a265326591b97164719361b34121303210a1b921a691b46194b1746193b971b47164714371936121303210a1b995a7ba97a19791b471b4619461737653215374b1ba71b971b4712130321091b7a197648775b491b471b4b174215387b1b971b47154713260814021303210
private theorem box18973_7_gram0_checked : box18973_7_gram0.checkToFrom row18973Orientation.signs (fun _ => false) box18973_7_start = true :=
  Tree.checkToFrom_close_eq box18973_7_gram0_run (by decide +kernel)

def box18973_7 : CoherenceTree 12 := .box box18973_7_gram0

theorem box18973_7_checked : box18973_7.withAngles row18973Pattern row18973Orientation.signs row18973Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18973Pattern) (s := row18973Orientation.signs) (cuts := row18973Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18973_7_gram0)
    box18973_7_start_eq box18973_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
