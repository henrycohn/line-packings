module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26050_0_start : Option (Grid 12) := box26050_0_startRows.map Grid.ofRows
private theorem box26050_0_start_eq : (some (angleStart row26050Pattern row26050Cuts (203787883138514, 204157319045446))) = box26050_0_start := by decide +kernel

private def box26050_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_0_start.bind (run row26050Orientation.signs 32 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b471928021303210b9a7829692802130321082969276a2733271928021303210b372ba32927182713271213032103271849021303210a97454a3849332717490439021303210))).map Grid.toRows)
private def box26050_0_gram0_run0 : Option (Grid 12) := box26050_0_gram0_run0Rows.map Grid.ofRows
private theorem box26050_0_gram0_run0_eq : (box26050_0_start.bind (run row26050Orientation.signs 32 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b471928021303210b9a7829692802130321082969276a2733271928021303210b372ba32927182713271213032103271849021303210a97454a3849332717490439021303210)) = box26050_0_gram0_run0 := by decide +kernel

private def box26050_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_0_gram0_run0.bind (run row26050Orientation.signs 32 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b47192802130))).map Grid.toRows)
private def box26050_0_gram0_run32 : Option (Grid 12) := box26050_0_gram0_run32Rows.map Grid.ofRows
private theorem box26050_0_gram0_run32_eq : (box26050_0_gram0_run0.bind (run row26050Orientation.signs 32 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b47192802130)) = box26050_0_gram0_run32 := by decide +kernel

private def box26050_0_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_0_gram0_run32.bind (run row26050Orientation.signs 12 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081))).map Grid.toRows)
private def box26050_0_gram0_run64 : Option (Grid 12) := box26050_0_gram0_run64Rows.map Grid.ofRows
private theorem box26050_0_gram0_run64_eq : (box26050_0_gram0_run32.bind (run row26050Orientation.signs 12 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081)) = box26050_0_gram0_run64 := by decide +kernel

private theorem box26050_0_gram0_run : box26050_0_start.bind (run row26050Orientation.signs 76 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b471928021303210b9a7829692802130321082969276a2733271928021303210b372ba32927182713271213032103271849021303210a97454a3849332717490439021303210) = box26050_0_gram0_run64 :=
  run_from_eq row26050Orientation.signs 32 44 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b471928021303210b9a7829692802130321082969276a2733271928021303210b372ba32927182713271213032103271849021303210a97454a3849332717490439021303210 box26050_0_gram0_run0_eq (run_from_eq row26050Orientation.signs 32 12 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b47192802130 box26050_0_gram0_run32_eq (box26050_0_gram0_run64_eq))

def box26050_0_gram0 : Tree 12 := .close 76 0xb45154b0b480b1a5b084b182b082a17254a1a281b0815081b4518451b490b9408296a1b5b185b983b182b082b372a172ba3285b154a1a281b451b32192803210a8b7b9a7b0978296a1b5b185b983b182ba32b471928021303210b9a7829692802130321082969276a2733271928021303210b372ba32927182713271213032103271849021303210a97454a3849332717490439021303210
private theorem box26050_0_gram0_checked : box26050_0_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_0_start = true :=
  Tree.checkToFrom_close_eq box26050_0_gram0_run (by decide +kernel)

def box26050_0 : CoherenceTree 12 := .box box26050_0_gram0

theorem box26050_0_checked : box26050_0.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26050_0_gram0)
    box26050_0_start_eq box26050_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
