module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram87_left.bind (run row27919Orientation.signs 20 0x32102130321021303210213032108521502121303210827321303210b1752173b781827132713210))).map Grid.toRows)
private def box27919_9_gram88_run0 : Option (Grid 12) := box27919_9_gram88_run0Rows.map Grid.ofRows
private theorem box27919_9_gram88_run0_eq : (box27919_9_gram87_left.bind (run row27919Orientation.signs 20 0x32102130321021303210213032108521502121303210827321303210b1752173b781827132713210)) = box27919_9_gram88_run0 := by decide +kernel

private theorem box27919_9_gram88_run : box27919_9_gram87_left.bind (run row27919Orientation.signs 20 0x32102130321021303210213032108521502121303210827321303210b1752173b781827132713210) = box27919_9_gram88_run0 :=
  box27919_9_gram88_run0_eq

private def box27919_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram88_run0 0 0 3 7 (80868917907515) false).map Grid.toRows)
private def box27919_9_gram88_left : Option (Grid 12) := box27919_9_gram88_leftRows.map Grid.ofRows
private theorem box27919_9_gram88_left_eq : splitChild? row27919Orientation.signs box27919_9_gram88_run0 0 0 3 7 (80868917907515) false = box27919_9_gram88_left := by decide +kernel

private def box27919_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram88_run0 0 0 3 7 (80868917907515) true).map Grid.toRows)
private def box27919_9_gram88_right : Option (Grid 12) := box27919_9_gram88_rightRows.map Grid.ofRows
private theorem box27919_9_gram88_right_eq : splitChild? row27919Orientation.signs box27919_9_gram88_run0 0 0 3 7 (80868917907515) true = box27919_9_gram88_right := by decide +kernel

private def box27919_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram88_left.bind (run row27919Orientation.signs 3 0x435097838273))).map Grid.toRows)
private def box27919_9_gram89_run0 : Option (Grid 12) := box27919_9_gram89_run0Rows.map Grid.ofRows
private theorem box27919_9_gram89_run0_eq : (box27919_9_gram88_left.bind (run row27919Orientation.signs 3 0x435097838273)) = box27919_9_gram89_run0 := by decide +kernel

private theorem box27919_9_gram89_run : box27919_9_gram88_left.bind (run row27919Orientation.signs 3 0x435097838273) = box27919_9_gram89_run0 :=
  box27919_9_gram89_run0_eq

private def box27919_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram89_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27919_9_gram89_left : Option (Grid 12) := box27919_9_gram89_leftRows.map Grid.ofRows
private theorem box27919_9_gram89_left_eq : splitChild? row27919Orientation.signs box27919_9_gram89_run0 0 0 1 7 (-103427988558199) false = box27919_9_gram89_left := by decide +kernel

private def box27919_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram89_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27919_9_gram89_right : Option (Grid 12) := box27919_9_gram89_rightRows.map Grid.ofRows
private theorem box27919_9_gram89_right_eq : splitChild? row27919Orientation.signs box27919_9_gram89_run0 0 0 1 7 (-103427988558199) true = box27919_9_gram89_right := by decide +kernel

private def box27919_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram89_left.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b3215321213063203210528797839683987385738273507363526052b28184715271532198702130632032105287b1758573817321738073507397536052813270325032b7815471537143718271527132717031))).map Grid.toRows)
private def box27919_9_gram90_run0 : Option (Grid 12) := box27919_9_gram90_run0Rows.map Grid.ofRows
private theorem box27919_9_gram90_run0_eq : (box27919_9_gram89_left.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b3215321213063203210528797839683987385738273507363526052b28184715271532198702130632032105287b1758573817321738073507397536052813270325032b7815471537143718271527132717031)) = box27919_9_gram90_run0 := by decide +kernel

private def box27919_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram90_run0.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b321532121306320321052879783968398738573))).map Grid.toRows)
private def box27919_9_gram90_run32 : Option (Grid 12) := box27919_9_gram90_run32Rows.map Grid.ofRows
private theorem box27919_9_gram90_run32_eq : (box27919_9_gram90_run0.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b321532121306320321052879783968398738573)) = box27919_9_gram90_run32 := by decide +kernel

private def box27919_9_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram90_run32.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321))).map Grid.toRows)
private def box27919_9_gram90_run64 : Option (Grid 12) := box27919_9_gram90_run64Rows.map Grid.ofRows
private theorem box27919_9_gram90_run64_eq : (box27919_9_gram90_run32.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321)) = box27919_9_gram90_run64 := by decide +kernel

private def box27919_9_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram90_run64.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b17596738573827390736073507397539253))).map Grid.toRows)
private def box27919_9_gram90_run96 : Option (Grid 12) := box27919_9_gram90_run96Rows.map Grid.ofRows
private theorem box27919_9_gram90_run96_eq : (box27919_9_gram90_run64.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b17596738573827390736073507397539253)) = box27919_9_gram90_run96 := by decide +kernel

private def box27919_9_gram90_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram90_run96.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b175857382739073))).map Grid.toRows)
private def box27919_9_gram90_run128 : Option (Grid 12) := box27919_9_gram90_run128Rows.map Grid.ofRows
private theorem box27919_9_gram90_run128_eq : (box27919_9_gram90_run96.bind (run row27919Orientation.signs 32 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b175857382739073)) = box27919_9_gram90_run128 := by decide +kernel

private def box27919_9_gram90_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram90_run128.bind (run row27919Orientation.signs 30 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b281))).map Grid.toRows)
private def box27919_9_gram90_run160 : Option (Grid 12) := box27919_9_gram90_run160Rows.map Grid.ofRows
private theorem box27919_9_gram90_run160_eq : (box27919_9_gram90_run128.bind (run row27919Orientation.signs 30 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b281)) = box27919_9_gram90_run160 := by decide +kernel

private theorem box27919_9_gram90_run : box27919_9_gram89_left.bind (run row27919Orientation.signs 190 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b3215321213063203210528797839683987385738273507363526052b28184715271532198702130632032105287b1758573817321738073507397536052813270325032b7815471537143718271527132717031) = box27919_9_gram90_run160 :=
  run_from_eq row27919Orientation.signs 32 158 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b3215321213063203210528797839683987385738273507363526052b28184715271532198702130632032105287b1758573817321738073507397536052813270325032b7815471537143718271527132717031 box27919_9_gram90_run0_eq (run_from_eq row27919Orientation.signs 32 126 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b321532121306320321052879783968398738573 box27919_9_gram90_run32_eq (run_from_eq row27919Orientation.signs 32 94 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321 box27919_9_gram90_run64_eq (run_from_eq row27919Orientation.signs 32 62 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b17596738573827390736073507397539253 box27919_9_gram90_run96_eq (run_from_eq row27919Orientation.signs 32 30 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b175857382739073 box27919_9_gram90_run128_eq (box27919_9_gram90_run160_eq)))))

def box27919_9_gram90 : Tree 12 := .close 190 0xa543a592a352a590a395a295a095a5749073a062a7429732a2914251a790a3b9528792b6a1946084857390739253a062ba4297329132a291b481b2818471854153219450321064a9528792b6b475b175a194608482739073b1529732913281327032b781b2815021945021309620321064a992b6b1758573827390736073507397539253b152763281327032b781b2818471854140315321945021309620321063b9b387528792b6b785b175967385738273907360735073975392534372b152763281327032b781b281847142518541b3215321502121306320321063b9b3875287b785b1759673857382736073b152763281327032b781b281b321532121306320321063b9b3875287b7858573827391739753965365b26352b152915260527642b28142518541b3215321213063203210528797839683987385738273507363526052b28184715271532198702130632032105287b1758573817321738073507397536052813270325032b7815471537143718271527132717031
private theorem box27919_9_gram90_checked : box27919_9_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram89_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram90_run (by decide +kernel)

private def box27919_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram89_right.bind (run row27919Orientation.signs 4 0x9875857397535371))).map Grid.toRows)
private def box27919_9_gram91_run0 : Option (Grid 12) := box27919_9_gram91_run0Rows.map Grid.ofRows
private theorem box27919_9_gram91_run0_eq : (box27919_9_gram89_right.bind (run row27919Orientation.signs 4 0x9875857397535371)) = box27919_9_gram91_run0 := by decide +kernel

private theorem box27919_9_gram91_run : box27919_9_gram89_right.bind (run row27919Orientation.signs 4 0x9875857397535371) = box27919_9_gram91_run0 :=
  box27919_9_gram91_run0_eq

private def box27919_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram91_run0 0 0 3 7 (75113766802955) false).map Grid.toRows)
private def box27919_9_gram91_left : Option (Grid 12) := box27919_9_gram91_leftRows.map Grid.ofRows
private theorem box27919_9_gram91_left_eq : splitChild? row27919Orientation.signs box27919_9_gram91_run0 0 0 3 7 (75113766802955) false = box27919_9_gram91_left := by decide +kernel

private def box27919_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram91_run0 0 0 3 7 (75113766802955) true).map Grid.toRows)
private def box27919_9_gram91_right : Option (Grid 12) := box27919_9_gram91_rightRows.map Grid.ofRows
private theorem box27919_9_gram91_right_eq : splitChild? row27919Orientation.signs box27919_9_gram91_run0 0 0 3 7 (75113766802955) true = box27919_9_gram91_right := by decide +kernel

private def box27919_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram91_left.bind (run row27919Orientation.signs 5 0x40315287978381734371))).map Grid.toRows)
private def box27919_9_gram92_run0 : Option (Grid 12) := box27919_9_gram92_run0Rows.map Grid.ofRows
private theorem box27919_9_gram92_run0_eq : (box27919_9_gram91_left.bind (run row27919Orientation.signs 5 0x40315287978381734371)) = box27919_9_gram92_run0 := by decide +kernel

private theorem box27919_9_gram92_run : box27919_9_gram91_left.bind (run row27919Orientation.signs 5 0x40315287978381734371) = box27919_9_gram92_run0 :=
  box27919_9_gram92_run0_eq

private def box27919_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram92_run0 0 0 1 7 (-97705804151322) false).map Grid.toRows)
private def box27919_9_gram92_left : Option (Grid 12) := box27919_9_gram92_leftRows.map Grid.ofRows
private theorem box27919_9_gram92_left_eq : splitChild? row27919Orientation.signs box27919_9_gram92_run0 0 0 1 7 (-97705804151322) false = box27919_9_gram92_left := by decide +kernel

private def box27919_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram92_run0 0 0 1 7 (-97705804151322) true).map Grid.toRows)
private def box27919_9_gram92_right : Option (Grid 12) := box27919_9_gram92_rightRows.map Grid.ofRows
private theorem box27919_9_gram92_right_eq : splitChild? row27919Orientation.signs box27919_9_gram92_run0 0 0 1 7 (-97705804151322) true = box27919_9_gram92_right := by decide +kernel

private def box27919_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram92_left.bind (run row27919Orientation.signs 32 0xa354a593a352a59032105287a395a095a543a062a291a5415341a04150212130a394a194608485739173907380739753945392538471547153714371827132717031))).map Grid.toRows)
private def box27919_9_gram93_run0 : Option (Grid 12) := box27919_9_gram93_run0Rows.map Grid.ofRows
private theorem box27919_9_gram93_run0_eq : (box27919_9_gram92_left.bind (run row27919Orientation.signs 32 0xa354a593a352a59032105287a395a095a543a062a291a5415341a04150212130a394a194608485739173907380739753945392538471547153714371827132717031)) = box27919_9_gram93_run0 := by decide +kernel

private def box27919_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram93_run0.bind (run row27919Orientation.signs 1 0xa354))).map Grid.toRows)
private def box27919_9_gram93_run32 : Option (Grid 12) := box27919_9_gram93_run32Rows.map Grid.ofRows
private theorem box27919_9_gram93_run32_eq : (box27919_9_gram93_run0.bind (run row27919Orientation.signs 1 0xa354)) = box27919_9_gram93_run32 := by decide +kernel

private theorem box27919_9_gram93_run : box27919_9_gram92_left.bind (run row27919Orientation.signs 33 0xa354a593a352a59032105287a395a095a543a062a291a5415341a04150212130a394a194608485739173907380739753945392538471547153714371827132717031) = box27919_9_gram93_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa354a593a352a59032105287a395a095a543a062a291a5415341a04150212130a394a194608485739173907380739753945392538471547153714371827132717031 box27919_9_gram93_run0_eq (box27919_9_gram93_run32_eq)

def box27919_9_gram93 : Tree 12 := .close 33 0xa354a593a352a59032105287a395a095a543a062a291a5415341a04150212130a394a194608485739173907380739753945392538471547153714371827132717031
private theorem box27919_9_gram93_checked : box27919_9_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram93_run (by decide +kernel)

private def box27919_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram92_right.bind (run row27919Orientation.signs 20 0x32a5a395a593a543a3525287a395a394a574a79153413270a1948573917394535471537143717031))).map Grid.toRows)
private def box27919_9_gram94_run0 : Option (Grid 12) := box27919_9_gram94_run0Rows.map Grid.ofRows
private theorem box27919_9_gram94_run0_eq : (box27919_9_gram92_right.bind (run row27919Orientation.signs 20 0x32a5a395a593a543a3525287a395a394a574a79153413270a1948573917394535471537143717031)) = box27919_9_gram94_run0 := by decide +kernel

private theorem box27919_9_gram94_run : box27919_9_gram92_right.bind (run row27919Orientation.signs 20 0x32a5a395a593a543a3525287a395a394a574a79153413270a1948573917394535471537143717031) = box27919_9_gram94_run0 :=
  box27919_9_gram94_run0_eq

def box27919_9_gram94 : Tree 12 := .close 20 0x32a5a395a593a543a3525287a395a394a574a79153413270a1948573917394535471537143717031
private theorem box27919_9_gram94_checked : box27919_9_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram94_run (by decide +kernel)

def box27919_9_gram92 : Tree 12 := .split 5 0x40315287978381734371 1 7 (-97705804151322) box27919_9_gram93 box27919_9_gram94
private theorem box27919_9_gram92_checked : box27919_9_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram91_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram92_run box27919_9_gram92_left_eq box27919_9_gram92_right_eq box27919_9_gram93_checked box27919_9_gram94_checked

private def box27919_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram91_right.bind (run row27919Orientation.signs 10 0x2130321040315021213097838273817343713271))).map Grid.toRows)
private def box27919_9_gram95_run0 : Option (Grid 12) := box27919_9_gram95_run0Rows.map Grid.ofRows
private theorem box27919_9_gram95_run0_eq : (box27919_9_gram91_right.bind (run row27919Orientation.signs 10 0x2130321040315021213097838273817343713271)) = box27919_9_gram95_run0 := by decide +kernel

private theorem box27919_9_gram95_run : box27919_9_gram91_right.bind (run row27919Orientation.signs 10 0x2130321040315021213097838273817343713271) = box27919_9_gram95_run0 :=
  box27919_9_gram95_run0_eq

private def box27919_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram95_run0 0 0 1 7 (-97705804151322) false).map Grid.toRows)
private def box27919_9_gram95_left : Option (Grid 12) := box27919_9_gram95_leftRows.map Grid.ofRows
private theorem box27919_9_gram95_left_eq : splitChild? row27919Orientation.signs box27919_9_gram95_run0 0 0 1 7 (-97705804151322) false = box27919_9_gram95_left := by decide +kernel

private def box27919_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram95_run0 0 0 1 7 (-97705804151322) true).map Grid.toRows)
private def box27919_9_gram95_right : Option (Grid 12) := box27919_9_gram95_rightRows.map Grid.ofRows
private theorem box27919_9_gram95_right_eq : splitChild? row27919Orientation.signs box27919_9_gram95_run0 0 0 1 7 (-97705804151322) true = box27919_9_gram95_right := by decide +kernel

private def box27919_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram95_left.bind (run row27919Orientation.signs 32 0xa593a543a352a59032105287a395a0958573a543a062a2915341a04140312130a394a1946084a5749283917390738073975394539253847154715371437132717031))).map Grid.toRows)
private def box27919_9_gram96_run0 : Option (Grid 12) := box27919_9_gram96_run0Rows.map Grid.ofRows
private theorem box27919_9_gram96_run0_eq : (box27919_9_gram95_left.bind (run row27919Orientation.signs 32 0xa593a543a352a59032105287a395a0958573a543a062a2915341a04140312130a394a1946084a5749283917390738073975394539253847154715371437132717031)) = box27919_9_gram96_run0 := by decide +kernel

private def box27919_9_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram96_run0.bind (run row27919Orientation.signs 1 0xa593))).map Grid.toRows)
private def box27919_9_gram96_run32 : Option (Grid 12) := box27919_9_gram96_run32Rows.map Grid.ofRows
private theorem box27919_9_gram96_run32_eq : (box27919_9_gram96_run0.bind (run row27919Orientation.signs 1 0xa593)) = box27919_9_gram96_run32 := by decide +kernel

private theorem box27919_9_gram96_run : box27919_9_gram95_left.bind (run row27919Orientation.signs 33 0xa593a543a352a59032105287a395a0958573a543a062a2915341a04140312130a394a1946084a5749283917390738073975394539253847154715371437132717031) = box27919_9_gram96_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa593a543a352a59032105287a395a0958573a543a062a2915341a04140312130a394a1946084a5749283917390738073975394539253847154715371437132717031 box27919_9_gram96_run0_eq (box27919_9_gram96_run32_eq)

def box27919_9_gram96 : Tree 12 := .close 33 0xa593a543a352a59032105287a395a0958573a543a062a2915341a04140312130a394a1946084a5749283917390738073975394539253847154715371437132717031
private theorem box27919_9_gram96_checked : box27919_9_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram96_run (by decide +kernel)

private def box27919_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram95_right.bind (run row27919Orientation.signs 32 0x32a5a395a593a543a352a5905287a395a0958573a543a062a291a281a841a5415341a0414031a8b9a394a19460849873917381739073807397539453925384715471537143717031))).map Grid.toRows)
private def box27919_9_gram97_run0 : Option (Grid 12) := box27919_9_gram97_run0Rows.map Grid.ofRows
private theorem box27919_9_gram97_run0_eq : (box27919_9_gram95_right.bind (run row27919Orientation.signs 32 0x32a5a395a593a543a352a5905287a395a0958573a543a062a291a281a841a5415341a0414031a8b9a394a19460849873917381739073807397539453925384715471537143717031)) = box27919_9_gram97_run0 := by decide +kernel

private def box27919_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram97_run0.bind (run row27919Orientation.signs 4 0x32a5a395a593a543))).map Grid.toRows)
private def box27919_9_gram97_run32 : Option (Grid 12) := box27919_9_gram97_run32Rows.map Grid.ofRows
private theorem box27919_9_gram97_run32_eq : (box27919_9_gram97_run0.bind (run row27919Orientation.signs 4 0x32a5a395a593a543)) = box27919_9_gram97_run32 := by decide +kernel

private theorem box27919_9_gram97_run : box27919_9_gram95_right.bind (run row27919Orientation.signs 36 0x32a5a395a593a543a352a5905287a395a0958573a543a062a291a281a841a5415341a0414031a8b9a394a19460849873917381739073807397539453925384715471537143717031) = box27919_9_gram97_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x32a5a395a593a543a352a5905287a395a0958573a543a062a291a281a841a5415341a0414031a8b9a394a19460849873917381739073807397539453925384715471537143717031 box27919_9_gram97_run0_eq (box27919_9_gram97_run32_eq)

def box27919_9_gram97 : Tree 12 := .close 36 0x32a5a395a593a543a352a5905287a395a0958573a543a062a291a281a841a5415341a0414031a8b9a394a19460849873917381739073807397539453925384715471537143717031
private theorem box27919_9_gram97_checked : box27919_9_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram97_run (by decide +kernel)

def box27919_9_gram95 : Tree 12 := .split 10 0x2130321040315021213097838273817343713271 1 7 (-97705804151322) box27919_9_gram96 box27919_9_gram97
private theorem box27919_9_gram95_checked : box27919_9_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram91_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram95_run box27919_9_gram95_left_eq box27919_9_gram95_right_eq box27919_9_gram96_checked box27919_9_gram97_checked

def box27919_9_gram91 : Tree 12 := .split 4 0x9875857397535371 3 7 (75113766802955) box27919_9_gram92 box27919_9_gram95
private theorem box27919_9_gram91_checked : box27919_9_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram89_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram91_run box27919_9_gram91_left_eq box27919_9_gram91_right_eq box27919_9_gram92_checked box27919_9_gram95_checked

def box27919_9_gram89 : Tree 12 := .split 3 0x435097838273 1 7 (-103427988558199) box27919_9_gram90 box27919_9_gram91
private theorem box27919_9_gram89_checked : box27919_9_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram88_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram89_run box27919_9_gram89_left_eq box27919_9_gram89_right_eq box27919_9_gram90_checked box27919_9_gram91_checked

private def box27919_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram88_right.bind (run row27919Orientation.signs 13 0x2130321070322130321098704350213097838073975332717031))).map Grid.toRows)
private def box27919_9_gram98_run0 : Option (Grid 12) := box27919_9_gram98_run0Rows.map Grid.ofRows
private theorem box27919_9_gram98_run0_eq : (box27919_9_gram88_right.bind (run row27919Orientation.signs 13 0x2130321070322130321098704350213097838073975332717031)) = box27919_9_gram98_run0 := by decide +kernel

private theorem box27919_9_gram98_run : box27919_9_gram88_right.bind (run row27919Orientation.signs 13 0x2130321070322130321098704350213097838073975332717031) = box27919_9_gram98_run0 :=
  box27919_9_gram98_run0_eq

private def box27919_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram98_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27919_9_gram98_left : Option (Grid 12) := box27919_9_gram98_leftRows.map Grid.ofRows
private theorem box27919_9_gram98_left_eq : splitChild? row27919Orientation.signs box27919_9_gram98_run0 0 0 1 7 (-103427988558199) false = box27919_9_gram98_left := by decide +kernel

private def box27919_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram98_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27919_9_gram98_right : Option (Grid 12) := box27919_9_gram98_rightRows.map Grid.ofRows
private theorem box27919_9_gram98_right_eq : splitChild? row27919Orientation.signs box27919_9_gram98_run0 0 0 1 7 (-103427988558199) true = box27919_9_gram98_right := by decide +kernel

private def box27919_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram98_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_9_gram99_run0 : Option (Grid 12) := box27919_9_gram99_run0Rows.map Grid.ofRows
private theorem box27919_9_gram99_run0_eq : (box27919_9_gram98_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_9_gram99_run0 := by decide +kernel

private theorem box27919_9_gram99_run : box27919_9_gram98_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_9_gram99_run0 :=
  box27919_9_gram99_run0_eq

def box27919_9_gram99 : Tree 12 := .close 1 0x3271
private theorem box27919_9_gram99_checked : box27919_9_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram98_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram99_run (by decide +kernel)

private def box27919_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram98_right.bind (run row27919Orientation.signs 6 0x632060525073975353215271))).map Grid.toRows)
private def box27919_9_gram100_run0 : Option (Grid 12) := box27919_9_gram100_run0Rows.map Grid.ofRows
private theorem box27919_9_gram100_run0_eq : (box27919_9_gram98_right.bind (run row27919Orientation.signs 6 0x632060525073975353215271)) = box27919_9_gram100_run0 := by decide +kernel

private theorem box27919_9_gram100_run : box27919_9_gram98_right.bind (run row27919Orientation.signs 6 0x632060525073975353215271) = box27919_9_gram100_run0 :=
  box27919_9_gram100_run0_eq

private def box27919_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram100_run0 0 0 3 7 (86624069012075) false).map Grid.toRows)
private def box27919_9_gram100_left : Option (Grid 12) := box27919_9_gram100_leftRows.map Grid.ofRows
private theorem box27919_9_gram100_left_eq : splitChild? row27919Orientation.signs box27919_9_gram100_run0 0 0 3 7 (86624069012075) false = box27919_9_gram100_left := by decide +kernel

private def box27919_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram100_run0 0 0 3 7 (86624069012075) true).map Grid.toRows)
private def box27919_9_gram100_right : Option (Grid 12) := box27919_9_gram100_rightRows.map Grid.ofRows
private theorem box27919_9_gram100_right_eq : splitChild? row27919Orientation.signs box27919_9_gram100_run0 0 0 3 7 (86624069012075) true = box27919_9_gram100_right := by decide +kernel

private def box27919_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram100_left.bind (run row27919Orientation.signs 32 0x21b66182618464a99470962092b69683b28163b9b397b1759683b781632063b9b397b78560849683b1526152b2818471403163b9b398b3979783928398738573827381739073807343717031))).map Grid.toRows)
private def box27919_9_gram101_run0 : Option (Grid 12) := box27919_9_gram101_run0Rows.map Grid.ofRows
private theorem box27919_9_gram101_run0_eq : (box27919_9_gram100_left.bind (run row27919Orientation.signs 32 0x21b66182618464a99470962092b69683b28163b9b397b1759683b781632063b9b397b78560849683b1526152b2818471403163b9b398b3979783928398738573827381739073807343717031)) = box27919_9_gram101_run0 := by decide +kernel

private def box27919_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram101_run0.bind (run row27919Orientation.signs 6 0x21b66182618464a994709620))).map Grid.toRows)
private def box27919_9_gram101_run32 : Option (Grid 12) := box27919_9_gram101_run32Rows.map Grid.ofRows
private theorem box27919_9_gram101_run32_eq : (box27919_9_gram101_run0.bind (run row27919Orientation.signs 6 0x21b66182618464a994709620)) = box27919_9_gram101_run32 := by decide +kernel

private theorem box27919_9_gram101_run : box27919_9_gram100_left.bind (run row27919Orientation.signs 38 0x21b66182618464a99470962092b69683b28163b9b397b1759683b781632063b9b397b78560849683b1526152b2818471403163b9b398b3979783928398738573827381739073807343717031) = box27919_9_gram101_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x21b66182618464a99470962092b69683b28163b9b397b1759683b781632063b9b397b78560849683b1526152b2818471403163b9b398b3979783928398738573827381739073807343717031 box27919_9_gram101_run0_eq (box27919_9_gram101_run32_eq)

def box27919_9_gram101 : Tree 12 := .close 38 0x21b66182618464a99470962092b69683b28163b9b397b1759683b781632063b9b397b78560849683b1526152b2818471403163b9b398b3979783928398738573827381739073807343717031
private theorem box27919_9_gram101_checked : box27919_9_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram101_run (by decide +kernel)

private def box27919_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram100_right.bind (run row27919Orientation.signs 8 0x21b66182615281322130827361733271))).map Grid.toRows)
private def box27919_9_gram102_run0 : Option (Grid 12) := box27919_9_gram102_run0Rows.map Grid.ofRows
private theorem box27919_9_gram102_run0_eq : (box27919_9_gram100_right.bind (run row27919Orientation.signs 8 0x21b66182615281322130827361733271)) = box27919_9_gram102_run0 := by decide +kernel

private theorem box27919_9_gram102_run : box27919_9_gram100_right.bind (run row27919Orientation.signs 8 0x21b66182615281322130827361733271) = box27919_9_gram102_run0 :=
  box27919_9_gram102_run0_eq

def box27919_9_gram102 : Tree 12 := .close 8 0x21b66182615281322130827361733271
private theorem box27919_9_gram102_checked : box27919_9_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram102_run (by decide +kernel)

def box27919_9_gram100 : Tree 12 := .split 6 0x632060525073975353215271 3 7 (86624069012075) box27919_9_gram101 box27919_9_gram102
private theorem box27919_9_gram100_checked : box27919_9_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram98_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram100_run box27919_9_gram100_left_eq box27919_9_gram100_right_eq box27919_9_gram101_checked box27919_9_gram102_checked

def box27919_9_gram98 : Tree 12 := .split 13 0x2130321070322130321098704350213097838073975332717031 1 7 (-103427988558199) box27919_9_gram99 box27919_9_gram100
private theorem box27919_9_gram98_checked : box27919_9_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram88_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram98_run box27919_9_gram98_left_eq box27919_9_gram98_right_eq box27919_9_gram99_checked box27919_9_gram100_checked

def box27919_9_gram88 : Tree 12 := .split 20 0x32102130321021303210213032108521502121303210827321303210b1752173b781827132713210 3 7 (80868917907515) box27919_9_gram89 box27919_9_gram98
theorem box27919_9_gram88_checked : box27919_9_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram88_run box27919_9_gram88_left_eq box27919_9_gram88_right_eq box27919_9_gram89_checked box27919_9_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
