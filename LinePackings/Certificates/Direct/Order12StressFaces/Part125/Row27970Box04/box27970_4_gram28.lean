module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box04.Bounds

/-! # Gram checks for row 27970 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram2_right.bind (run row27970Orientation.signs 6 0xb34143b8b34175b484b1b451))).map Grid.toRows)
private def box27970_4_gram28_run0 : Option (Grid 12) := box27970_4_gram28_run0Rows.map Grid.ofRows
private theorem box27970_4_gram28_run0_eq : (box27970_4_gram2_right.bind (run row27970Orientation.signs 6 0xb34143b8b34175b484b1b451)) = box27970_4_gram28_run0 := by decide +kernel

private theorem box27970_4_gram28_run : box27970_4_gram2_right.bind (run row27970Orientation.signs 6 0xb34143b8b34175b484b1b451) = box27970_4_gram28_run0 :=
  box27970_4_gram28_run0_eq

private def box27970_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram28_run0 0 0 3 11 (-136961115983662) false).map Grid.toRows)
private def box27970_4_gram28_left : Option (Grid 12) := box27970_4_gram28_leftRows.map Grid.ofRows
private theorem box27970_4_gram28_left_eq : splitChild? row27970Orientation.signs box27970_4_gram28_run0 0 0 3 11 (-136961115983662) false = box27970_4_gram28_left := by decide +kernel

private def box27970_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram28_run0 0 0 3 11 (-136961115983662) true).map Grid.toRows)
private def box27970_4_gram28_right : Option (Grid 12) := box27970_4_gram28_rightRows.map Grid.ofRows
private theorem box27970_4_gram28_right_eq : splitChild? row27970Orientation.signs box27970_4_gram28_run0 0 0 3 11 (-136961115983662) true = box27970_4_gram28_right := by decide +kernel

private def box27970_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram28_left.bind (run row27970Orientation.signs 32 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b391b3b193819396839183b08384b143b18091b781b451b34163b943b875b463b498b391b3b19381939183b7819681b451b34143b8619898b391b361b3b18343b1))).map Grid.toRows)
private def box27970_4_gram29_run0 : Option (Grid 12) := box27970_4_gram29_run0Rows.map Grid.ofRows
private theorem box27970_4_gram29_run0_eq : (box27970_4_gram28_left.bind (run row27970Orientation.signs 32 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b391b3b193819396839183b08384b143b18091b781b451b34163b943b875b463b498b391b3b19381939183b7819681b451b34143b8619898b391b361b3b18343b1)) = box27970_4_gram29_run0 := by decide +kernel

private def box27970_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram29_run0.bind (run row27970Orientation.signs 32 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b3))).map Grid.toRows)
private def box27970_4_gram29_run32 : Option (Grid 12) := box27970_4_gram29_run32Rows.map Grid.ofRows
private theorem box27970_4_gram29_run32_eq : (box27970_4_gram29_run0.bind (run row27970Orientation.signs 32 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b3)) = box27970_4_gram29_run32 := by decide +kernel

private def box27970_4_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram29_run32.bind (run row27970Orientation.signs 31 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b0318031))).map Grid.toRows)
private def box27970_4_gram29_run64 : Option (Grid 12) := box27970_4_gram29_run64Rows.map Grid.ofRows
private theorem box27970_4_gram29_run64_eq : (box27970_4_gram29_run32.bind (run row27970Orientation.signs 31 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b0318031)) = box27970_4_gram29_run64 := by decide +kernel

private theorem box27970_4_gram29_run : box27970_4_gram28_left.bind (run row27970Orientation.signs 95 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b391b3b193819396839183b08384b143b18091b781b451b34163b943b875b463b498b391b3b19381939183b7819681b451b34143b8619898b391b361b3b18343b1) = box27970_4_gram29_run64 :=
  run_from_eq row27970Orientation.signs 32 63 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b391b3b193819396839183b08384b143b18091b781b451b34163b943b875b463b498b391b3b19381939183b7819681b451b34143b8619898b391b361b3b18343b1 box27970_4_gram29_run0_eq (run_from_eq row27970Orientation.signs 32 31 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b3 box27970_4_gram29_run32_eq (box27970_4_gram29_run64_eq))

def box27970_4_gram29 : Tree 12 := .close 95 0xa062a2919281827182302130321021b692a632a6a395a19563b4a19498b391b361b381939683b1839183a253a05360b243b150b1b451b3415341b031803194b0325063b960b943b852b6a39563b498b365b381939683b183b0839083b273527375b143b150b1b781b451b3415341b0318031403163b973b843b863b498b391b3b193819396839183b08384b143b18091b781b451b34163b943b875b463b498b391b3b19381939183b7819681b451b34143b8619898b391b361b3b18343b1
private theorem box27970_4_gram29_checked : box27970_4_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram29_run (by decide +kernel)

private def box27970_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram28_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_4_gram30_run0 : Option (Grid 12) := box27970_4_gram30_run0Rows.map Grid.ofRows
private theorem box27970_4_gram30_run0_eq : (box27970_4_gram28_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_4_gram30_run0 := by decide +kernel

private theorem box27970_4_gram30_run : box27970_4_gram28_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_4_gram30_run0 :=
  box27970_4_gram30_run0_eq

private def box27970_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram30_run0 0 0 1 11 (88303735957384) false).map Grid.toRows)
private def box27970_4_gram30_left : Option (Grid 12) := box27970_4_gram30_leftRows.map Grid.ofRows
private theorem box27970_4_gram30_left_eq : splitChild? row27970Orientation.signs box27970_4_gram30_run0 0 0 1 11 (88303735957384) false = box27970_4_gram30_left := by decide +kernel

private def box27970_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram30_run0 0 0 1 11 (88303735957384) true).map Grid.toRows)
private def box27970_4_gram30_right : Option (Grid 12) := box27970_4_gram30_rightRows.map Grid.ofRows
private theorem box27970_4_gram30_right_eq : splitChild? row27970Orientation.signs box27970_4_gram30_run0 0 0 1 11 (88303735957384) true = box27970_4_gram30_right := by decide +kernel

private def box27970_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram30_left.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_4_gram31_run0 : Option (Grid 12) := box27970_4_gram31_run0Rows.map Grid.ofRows
private theorem box27970_4_gram31_run0_eq : (box27970_4_gram30_left.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_4_gram31_run0 := by decide +kernel

private theorem box27970_4_gram31_run : box27970_4_gram30_left.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_4_gram31_run0 :=
  box27970_4_gram31_run0_eq

private def box27970_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram31_run0 0 0 3 11 (-124365558642103) false).map Grid.toRows)
private def box27970_4_gram31_left : Option (Grid 12) := box27970_4_gram31_leftRows.map Grid.ofRows
private theorem box27970_4_gram31_left_eq : splitChild? row27970Orientation.signs box27970_4_gram31_run0 0 0 3 11 (-124365558642103) false = box27970_4_gram31_left := by decide +kernel

private def box27970_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram31_run0 0 0 3 11 (-124365558642103) true).map Grid.toRows)
private def box27970_4_gram31_right : Option (Grid 12) := box27970_4_gram31_rightRows.map Grid.ofRows
private theorem box27970_4_gram31_right_eq : splitChild? row27970Orientation.signs box27970_4_gram31_run0 0 0 3 11 (-124365558642103) true = box27970_4_gram31_right := by decide +kernel

private def box27970_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram31_left.bind (run row27970Orientation.signs 32 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a791978194b060b973b852b671b497a4a19465b3908350b18091b78194b063b9819396839183b0839083a75380915341403163b973b843b896b463b498b391b343b1b031))).map Grid.toRows)
private def box27970_4_gram32_run0 : Option (Grid 12) := box27970_4_gram32_run0Rows.map Grid.ofRows
private theorem box27970_4_gram32_run0_eq : (box27970_4_gram31_left.bind (run row27970Orientation.signs 32 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a791978194b060b973b852b671b497a4a19465b3908350b18091b78194b063b9819396839183b0839083a75380915341403163b973b843b896b463b498b391b343b1b031)) = box27970_4_gram32_run0 := by decide +kernel

private def box27970_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram32_run0.bind (run row27970Orientation.signs 32 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a7919781))).map Grid.toRows)
private def box27970_4_gram32_run32 : Option (Grid 12) := box27970_4_gram32_run32Rows.map Grid.ofRows
private theorem box27970_4_gram32_run32_eq : (box27970_4_gram32_run0.bind (run row27970Orientation.signs 32 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a7919781)) = box27970_4_gram32_run32 := by decide +kernel

private def box27970_4_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram32_run32.bind (run row27970Orientation.signs 32 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba74))).map Grid.toRows)
private def box27970_4_gram32_run64 : Option (Grid 12) := box27970_4_gram32_run64Rows.map Grid.ofRows
private theorem box27970_4_gram32_run64_eq : (box27970_4_gram32_run32.bind (run row27970Orientation.signs 32 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba74)) = box27970_4_gram32_run64 := by decide +kernel

private def box27970_4_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram32_run64.bind (run row27970Orientation.signs 9 0xa3b9b2a697a4ba74a253a05360b2a062a791))).map Grid.toRows)
private def box27970_4_gram32_run96 : Option (Grid 12) := box27970_4_gram32_run96Rows.map Grid.ofRows
private theorem box27970_4_gram32_run96_eq : (box27970_4_gram32_run64.bind (run row27970Orientation.signs 9 0xa3b9b2a697a4ba74a253a05360b2a062a791)) = box27970_4_gram32_run96 := by decide +kernel

private theorem box27970_4_gram32_run : box27970_4_gram31_left.bind (run row27970Orientation.signs 105 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a791978194b060b973b852b671b497a4a19465b3908350b18091b78194b063b9819396839183b0839083a75380915341403163b973b843b896b463b498b391b343b1b031) = box27970_4_gram32_run96 :=
  run_from_eq row27970Orientation.signs 32 73 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a791978194b060b973b852b671b497a4a19465b3908350b18091b78194b063b9819396839183b0839083a75380915341403163b973b843b896b463b498b391b343b1b031 box27970_4_gram32_run0_eq (run_from_eq row27970Orientation.signs 32 41 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a7919781 box27970_4_gram32_run32_eq (run_from_eq row27970Orientation.signs 32 9 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba74 box27970_4_gram32_run64_eq (box27970_4_gram32_run96_eq)))

private def box27970_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram32_run96 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box27970_4_gram32_left : Option (Grid 12) := box27970_4_gram32_leftRows.map Grid.ofRows
private theorem box27970_4_gram32_left_eq : splitChild? row27970Orientation.signs box27970_4_gram32_run96 0 0 1 11 (76570603285805) false = box27970_4_gram32_left := by decide +kernel

private def box27970_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram32_run96 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box27970_4_gram32_right : Option (Grid 12) := box27970_4_gram32_rightRows.map Grid.ofRows
private theorem box27970_4_gram32_right_eq : splitChild? row27970Orientation.signs box27970_4_gram32_run96 0 0 1 11 (76570603285805) true = box27970_4_gram32_right := by decide +kernel

private def box27970_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram32_left.bind (run row27970Orientation.signs 32 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3b0a350a39083a253a053a062a7919781534152b0ba903250a3b960b943b8b2a663b471b480b4ba74a25360b2a06284b143b150b140b1a791b781b451b031a1b0))).map Grid.toRows)
private def box27970_4_gram33_run0 : Option (Grid 12) := box27970_4_gram33_run0Rows.map Grid.ofRows
private theorem box27970_4_gram33_run0_eq : (box27970_4_gram32_left.bind (run row27970Orientation.signs 32 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3b0a350a39083a253a053a062a7919781534152b0ba903250a3b960b943b8b2a663b471b480b4ba74a25360b2a06284b143b150b140b1a791b781b451b031a1b0)) = box27970_4_gram33_run0 := by decide +kernel

private def box27970_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram33_run0.bind (run row27970Orientation.signs 12 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3))).map Grid.toRows)
private def box27970_4_gram33_run32 : Option (Grid 12) := box27970_4_gram33_run32Rows.map Grid.ofRows
private theorem box27970_4_gram33_run32_eq : (box27970_4_gram33_run0.bind (run row27970Orientation.signs 12 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3)) = box27970_4_gram33_run32 := by decide +kernel

private theorem box27970_4_gram33_run : box27970_4_gram32_left.bind (run row27970Orientation.signs 44 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3b0a350a39083a253a053a062a7919781534152b0ba903250a3b960b943b8b2a663b471b480b4ba74a25360b2a06284b143b150b140b1a791b781b451b031a1b0) = box27970_4_gram33_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3b0a350a39083a253a053a062a7919781534152b0ba903250a3b960b943b8b2a663b471b480b4ba74a25360b2a06284b143b150b140b1a791b781b451b031a1b0 box27970_4_gram33_run0_eq (box27970_4_gram33_run32_eq)

def box27970_4_gram33 : Tree 12 := .close 44 0xb721b2a0ba90a25052302130ba2052b6b2a632a6ba7465a3b0a350a39083a253a053a062a7919781534152b0ba903250a3b960b943b8b2a663b471b480b4ba74a25360b2a06284b143b150b140b1a791b781b451b031a1b0
private theorem box27970_4_gram33_checked : box27970_4_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram33_run (by decide +kernel)

private def box27970_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram32_right.bind (run row27970Orientation.signs 17 0xa062a291928182719230213060b992a632a663b4a053a14360b243b150b1b451b031))).map Grid.toRows)
private def box27970_4_gram34_run0 : Option (Grid 12) := box27970_4_gram34_run0Rows.map Grid.ofRows
private theorem box27970_4_gram34_run0_eq : (box27970_4_gram32_right.bind (run row27970Orientation.signs 17 0xa062a291928182719230213060b992a632a663b4a053a14360b243b150b1b451b031)) = box27970_4_gram34_run0 := by decide +kernel

private theorem box27970_4_gram34_run : box27970_4_gram32_right.bind (run row27970Orientation.signs 17 0xa062a291928182719230213060b992a632a663b4a053a14360b243b150b1b451b031) = box27970_4_gram34_run0 :=
  box27970_4_gram34_run0_eq

def box27970_4_gram34 : Tree 12 := .close 17 0xa062a291928182719230213060b992a632a663b4a053a14360b243b150b1b451b031
private theorem box27970_4_gram34_checked : box27970_4_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram34_run (by decide +kernel)

def box27970_4_gram32 : Tree 12 := .split 105 0xa3b9b2a697a4ba74a253a05360b2a062a791a1b0a3b9b2a697a4ba74a253a053a062a791a1b0a3b997a4ba74a05360b2a062a791a1b0a3b9b2a697a4ba745273a253a05360b2a791a1b0a3b973b8b2a6ba745273a06275b1a791b781a1b0a253a05360b2a0629781a3b9b2a671b497a4ba74ba935273a253a791a3b973b897a4ba74527375b1a791b78197a4a194a791978194b060b973b852b671b497a4a19465b3908350b18091b78194b063b9819396839183b0839083a75380915341403163b973b843b896b463b498b391b343b1b031 1 11 (76570603285805) box27970_4_gram33 box27970_4_gram34
private theorem box27970_4_gram32_checked : box27970_4_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram32_run box27970_4_gram32_left_eq box27970_4_gram32_right_eq box27970_4_gram33_checked box27970_4_gram34_checked

private def box27970_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram31_right.bind (run row27970Orientation.signs 9 0xa89385939183b083809163b943b898b391b3))).map Grid.toRows)
private def box27970_4_gram35_run0 : Option (Grid 12) := box27970_4_gram35_run0Rows.map Grid.ofRows
private theorem box27970_4_gram35_run0_eq : (box27970_4_gram31_right.bind (run row27970Orientation.signs 9 0xa89385939183b083809163b943b898b391b3)) = box27970_4_gram35_run0 := by decide +kernel

private theorem box27970_4_gram35_run : box27970_4_gram31_right.bind (run row27970Orientation.signs 9 0xa89385939183b083809163b943b898b391b3) = box27970_4_gram35_run0 :=
  box27970_4_gram35_run0_eq

private def box27970_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram35_run0 0 0 1 11 (76570603285805) false).map Grid.toRows)
private def box27970_4_gram35_left : Option (Grid 12) := box27970_4_gram35_leftRows.map Grid.ofRows
private theorem box27970_4_gram35_left_eq : splitChild? row27970Orientation.signs box27970_4_gram35_run0 0 0 1 11 (76570603285805) false = box27970_4_gram35_left := by decide +kernel

private def box27970_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_4_gram35_run0 0 0 1 11 (76570603285805) true).map Grid.toRows)
private def box27970_4_gram35_right : Option (Grid 12) := box27970_4_gram35_rightRows.map Grid.ofRows
private theorem box27970_4_gram35_right_eq : splitChild? row27970Orientation.signs box27970_4_gram35_run0 0 0 1 11 (76570603285805) true = box27970_4_gram35_right := by decide +kernel

private def box27970_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram35_left.bind (run row27970Orientation.signs 32 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b052b042b021b09230a3b9b2a6ba74a2533270a740a395a09595b39083527375b170b1b781534173b871b480b470b481b384b143b152b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram36_run0 : Option (Grid 12) := box27970_4_gram36_run0Rows.map Grid.ofRows
private theorem box27970_4_gram36_run0_eq : (box27970_4_gram35_left.bind (run row27970Orientation.signs 32 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b052b042b021b09230a3b9b2a6ba74a2533270a740a395a09595b39083527375b170b1b781534173b871b480b470b481b384b143b152b150b140b1b781b451b031)) = box27970_4_gram36_run0 := by decide +kernel

private def box27970_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram36_run0.bind (run row27970Orientation.signs 14 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b0))).map Grid.toRows)
private def box27970_4_gram36_run32 : Option (Grid 12) := box27970_4_gram36_run32Rows.map Grid.ofRows
private theorem box27970_4_gram36_run32_eq : (box27970_4_gram36_run0.bind (run row27970Orientation.signs 14 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b0)) = box27970_4_gram36_run32 := by decide +kernel

private theorem box27970_4_gram36_run : box27970_4_gram35_left.bind (run row27970Orientation.signs 46 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b052b042b021b09230a3b9b2a6ba74a2533270a740a395a09595b39083527375b170b1b781534173b871b480b470b481b384b143b152b150b140b1b781b451b031) = box27970_4_gram36_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b052b042b021b09230a3b9b2a6ba74a2533270a740a395a09595b39083527375b170b1b781534173b871b480b470b481b384b143b152b150b140b1b781b451b031 box27970_4_gram36_run0_eq (box27970_4_gram36_run32_eq)

def box27970_4_gram36 : Tree 12 := .close 46 0x42a942b7a2b692b6b2a696b4ba93a25352b142b19281b271827194b052b042b021b09230a3b9b2a6ba74a2533270a740a395a09595b39083527375b170b1b781534173b871b480b470b481b384b143b152b150b140b1b781b451b031
private theorem box27970_4_gram36_checked : box27970_4_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27970_4_gram36_run (by decide +kernel)

private def box27970_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram35_right.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4a184ba93a1939683b08390835273a753a253b741754153414031a8b9a3b994b873b843b8a89563b471b480b45274ba5491b375b184b143b152b1b781b451b031))).map Grid.toRows)
private def box27970_4_gram37_run0 : Option (Grid 12) := box27970_4_gram37_run0Rows.map Grid.ofRows
private theorem box27970_4_gram37_run0_eq : (box27970_4_gram35_right.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4a184ba93a1939683b08390835273a753a253b741754153414031a8b9a3b994b873b843b8a89563b471b480b45274ba5491b375b184b143b152b1b781b451b031)) = box27970_4_gram37_run0 := by decide +kernel

private def box27970_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram37_run0.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4))).map Grid.toRows)
private def box27970_4_gram37_run32 : Option (Grid 12) := box27970_4_gram37_run32Rows.map Grid.ofRows
private theorem box27970_4_gram37_run32_eq : (box27970_4_gram37_run0.bind (run row27970Orientation.signs 32 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4)) = box27970_4_gram37_run32 := by decide +kernel

private def box27970_4_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram37_run32.bind (run row27970Orientation.signs 6 0xa062a281a871827121303210))).map Grid.toRows)
private def box27970_4_gram37_run64 : Option (Grid 12) := box27970_4_gram37_run64Rows.map Grid.ofRows
private theorem box27970_4_gram37_run64_eq : (box27970_4_gram37_run32.bind (run row27970Orientation.signs 6 0xa062a281a871827121303210)) = box27970_4_gram37_run64 := by decide +kernel

private theorem box27970_4_gram37_run : box27970_4_gram35_right.bind (run row27970Orientation.signs 70 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4a184ba93a1939683b08390835273a753a253b741754153414031a8b9a3b994b873b843b8a89563b471b480b45274ba5491b375b184b143b152b1b781b451b031) = box27970_4_gram37_run64 :=
  run_from_eq row27970Orientation.signs 32 38 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4a184ba93a1939683b08390835273a753a253b741754153414031a8b9a3b994b873b843b8a89563b471b480b45274ba5491b375b184b143b152b1b781b451b031 box27970_4_gram37_run0_eq (run_from_eq row27970Orientation.signs 32 6 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4 box27970_4_gram37_run32_eq (box27970_4_gram37_run64_eq))

def box27970_4_gram37 : Tree 12 := .close 70 0xa062a281a871827121303210a8b960a932a6a1b4ba74a253a05360b2a062a79152b0ba9021909230a3b952b6b2a692a697a4ba7465b39083a253a053a06250b1a791978163b960b980b497a4a184ba93a1939683b08390835273a753a253b741754153414031a8b9a3b994b873b843b8a89563b471b480b45274ba5491b375b184b143b152b1b781b451b031
private theorem box27970_4_gram37_checked : box27970_4_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram37_run (by decide +kernel)

def box27970_4_gram35 : Tree 12 := .split 9 0xa89385939183b083809163b943b898b391b3 1 11 (76570603285805) box27970_4_gram36 box27970_4_gram37
private theorem box27970_4_gram35_checked : box27970_4_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram35_run box27970_4_gram35_left_eq box27970_4_gram35_right_eq box27970_4_gram36_checked box27970_4_gram37_checked

def box27970_4_gram31 : Tree 12 := .split 2 0xb781b451 3 11 (-124365558642103) box27970_4_gram32 box27970_4_gram35
private theorem box27970_4_gram31_checked : box27970_4_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27970_4_gram31_run box27970_4_gram31_left_eq box27970_4_gram31_right_eq box27970_4_gram32_checked box27970_4_gram35_checked

private def box27970_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram30_right.bind (run row27970Orientation.signs 32 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154705498b396839083527384b143b1b781b451b7417541b3415341b0415041b031403163b973b843b875b463b471b480b4b15484b143b150b1b781b451b051b031))).map Grid.toRows)
private def box27970_4_gram38_run0 : Option (Grid 12) := box27970_4_gram38_run0Rows.map Grid.ofRows
private theorem box27970_4_gram38_run0_eq : (box27970_4_gram30_right.bind (run row27970Orientation.signs 32 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154705498b396839083527384b143b1b781b451b7417541b3415341b0415041b031403163b973b843b875b463b471b480b4b15484b143b150b1b781b451b051b031)) = box27970_4_gram38_run0 := by decide +kernel

private def box27970_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram38_run0.bind (run row27970Orientation.signs 32 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154))).map Grid.toRows)
private def box27970_4_gram38_run32 : Option (Grid 12) := box27970_4_gram38_run32Rows.map Grid.ofRows
private theorem box27970_4_gram38_run32_eq : (box27970_4_gram38_run0.bind (run row27970Orientation.signs 32 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154)) = box27970_4_gram38_run32 := by decide +kernel

private def box27970_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram38_run32.bind (run row27970Orientation.signs 32 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4))).map Grid.toRows)
private def box27970_4_gram38_run64 : Option (Grid 12) := box27970_4_gram38_run64Rows.map Grid.ofRows
private theorem box27970_4_gram38_run64_eq : (box27970_4_gram38_run32.bind (run row27970Orientation.signs 32 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4)) = box27970_4_gram38_run64 := by decide +kernel

private def box27970_4_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_4_gram38_run64.bind (run row27970Orientation.signs 5 0x92819871827197218230))).map Grid.toRows)
private def box27970_4_gram38_run96 : Option (Grid 12) := box27970_4_gram38_run96Rows.map Grid.ofRows
private theorem box27970_4_gram38_run96_eq : (box27970_4_gram38_run64.bind (run row27970Orientation.signs 5 0x92819871827197218230)) = box27970_4_gram38_run96 := by decide +kernel

private theorem box27970_4_gram38_run : box27970_4_gram30_right.bind (run row27970Orientation.signs 101 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154705498b396839083527384b143b1b781b451b7417541b3415341b0415041b031403163b973b843b875b463b471b480b4b15484b143b150b1b781b451b051b031) = box27970_4_gram38_run96 :=
  run_from_eq row27970Orientation.signs 32 69 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154705498b396839083527384b143b1b781b451b7417541b3415341b0415041b031403163b973b843b875b463b471b480b4b15484b143b150b1b781b451b051b031 box27970_4_gram38_run0_eq (run_from_eq row27970Orientation.signs 32 37 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154 box27970_4_gram38_run32_eq (run_from_eq row27970Orientation.signs 32 5 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4 box27970_4_gram38_run64_eq (box27970_4_gram38_run96_eq)))

def box27970_4_gram38 : Tree 12 := .close 101 0x9281987182719721823021303210219792a632a663b480b497a491b396839183a25343b1a791978192818271b341534194b021903270a3b963b973b843b852b692a663b492b471b497a4ba74b154705498b365b3a1b391b39683918390835273a753a253b451b741b3415341b0415041b031403194b052b0327063b973b843b8a39563b480b4ba54b154705498b396839083527384b143b1b781b451b7417541b3415341b0415041b031403163b973b843b875b463b471b480b4b15484b143b150b1b781b451b051b031
private theorem box27970_4_gram38_checked : box27970_4_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27970_4_gram38_run (by decide +kernel)

def box27970_4_gram30 : Tree 12 := .split 1 0x98b3 1 11 (88303735957384) box27970_4_gram31 box27970_4_gram38
private theorem box27970_4_gram30_checked : box27970_4_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram30_run box27970_4_gram30_left_eq box27970_4_gram30_right_eq box27970_4_gram31_checked box27970_4_gram38_checked

def box27970_4_gram28 : Tree 12 := .split 6 0xb34143b8b34175b484b1b451 3 11 (-136961115983662) box27970_4_gram29 box27970_4_gram30
theorem box27970_4_gram28_checked : box27970_4_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_4_gram28_run box27970_4_gram28_left_eq box27970_4_gram28_right_eq box27970_4_gram29_checked box27970_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
