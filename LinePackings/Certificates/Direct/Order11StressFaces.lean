module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order11.Bank
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Certificates.Direct.FaceGroupIndices
public import LinePackings.Certificates.Direct.Order11StressFaces.Part00
public import LinePackings.Certificates.Direct.Order11StressFaces.Part01
public import LinePackings.Certificates.Direct.Order11StressFaces.Part02
public import LinePackings.Certificates.Direct.Order11StressFaces.Part03
public import LinePackings.Certificates.Direct.Order11StressFaces.Part04
public import LinePackings.Certificates.Direct.Order11StressFaces.Part05
public import LinePackings.Certificates.Direct.Order11StressFaces.Part06
public import LinePackings.Certificates.Direct.Order11StressFaces.Part07
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08
public import LinePackings.Certificates.Direct.Order11StressFaces.Part09
public import LinePackings.Certificates.Direct.Order11StressFaces.Part10
public import LinePackings.Certificates.Direct.Order11StressFaces.Part11
public import LinePackings.Certificates.Direct.Order11StressFaces.Part12
public import LinePackings.Certificates.Direct.Order11StressFaces.Part13
public import LinePackings.Certificates.Direct.Order11StressFaces.Part14
public import LinePackings.Certificates.Direct.Order11StressFaces.Part15
public import LinePackings.Certificates.Direct.Order11StressFaces.Part16
public import LinePackings.Certificates.Direct.Order11StressFaces.Part17
public import LinePackings.Certificates.Direct.Order11StressFaces.Part18
public import LinePackings.Certificates.Direct.Order11StressFaces.Part19
public import LinePackings.Certificates.Direct.Order11StressFaces.Part20
public import LinePackings.Certificates.Direct.Order11StressFaces.Part21
public import LinePackings.Certificates.Direct.Order11StressFaces.Part22
public import LinePackings.Certificates.Direct.Order11StressFaces.Part23
public import LinePackings.Certificates.Direct.Order11StressFaces.Part24
public import LinePackings.Certificates.Direct.Order11StressFaces.Part25
public import LinePackings.Certificates.Direct.Order11StressFaces.Part26
public import LinePackings.Certificates.Direct.Order11StressFaces.Part27
public import LinePackings.Certificates.Direct.Order11StressFaces.Part28
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29
public import LinePackings.Certificates.Direct.Order11StressFaces.Part30

/-! # Lookup of 367 11-line stress cases

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram

def groups : Array (List (FaceCase 11 Order11.bounds tab11)) := #[
  [], [], [], [], [],
  [], [case783], [], [case1073], [],
  [], [], [], [case1693], [],
  [], [case2062, case2108], [case2190, case2192], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [case11051, case11095], [case11219, case11239], [], [case11454],
  [], [], [], [], [],
  [], [case12366], [], [case12552, case12559, case12576, case12577], [case12799],
  [case12848], [case12961], [case13177], [case13204, case13205, case13206, case13214, case13267], [case13401],
  [], [], [], [case13885, case13889, case13896], [case13956, case14058],
  [case14119, case14122, case14123, case14126, case14128, case14129, case14146], [], [], [], [],
  [case14787, case14795], [], [], [], [],
  [], [], [], [], [case15926, case15948, case15965, case15971, case15979, case15993],
  [case16034, case16035, case16074, case16092], [case16156, case16204, case16209, case16218, case16219, case16220], [case16325, case16363], [case16397], [case16523, case16524, case16532, case16552, case16553, case16556, case16561, case16564, case16565, case16578],
  [case16763], [case16775, case16862, case16878, case16881, case16882, case16883, case16893], [case16903, case16912, case16924, case16929, case16930, case16952, case16953, case16954], [case17027, case17092, case17094, case17095, case17097, case17099, case17132, case17147], [case17156, case17250, case17251, case17254],
  [], [case17470, case17471, case17472, case17492, case17493, case17495, case17496, case17497, case17500, case17503, case17504, case17505], [case17575, case17617, case17620, case17621, case17622, case17623], [case17726, case17742, case17744, case17745, case17748, case17750, case17753], [],
  [case18034, case18047], [case18087, case18091, case18111], [case18182, case18239, case18295], [case18337], [],
  [], [], [], [case19042, case19044, case19051], [case19088],
  [case19257], [case19415], [case19572], [], [case19807],
  [case19846, case19851, case19863], [], [], [], [],
  [], [], [case20818, case20827, case20847], [case20881, case20929, case20962], [],
  [], [case21326], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [], [], [],
  [], [], [case23949, case24026, case24049, case24053], [case24140, case24151, case24156, case24160, case24162], [case24292],
  [case24326], [], [case24609], [case24819], [case24907, case24957],
  [case24966, case25035], [case25092, case25115], [], [case25436, case25441, case25446, case25448, case25449], [],
  [], [case25853], [case25949], [], [],
  [], [], [case26557, case26563, case26581], [case26685], [],
  [], [], [case27142, case27167, case27192, case27230, case27260], [], [],
  [case27549, case27606], [case27670], [], [], [],
  [case28207], [], [], [case28610, case28613, case28618], [],
  [], [], [case29175], [case29278], [case29404],
  [], [case29664, case29667, case29668, case29669, case29672, case29674, case29675, case29683, case29693], [case29736, case29750, case29810, case29815], [], [],
  [], [case30214, case30222, case30326, case30327, case30328, case30330, case30331, case30334], [case30339, case30344, case30445, case30461], [case30536, case30542, case30544], [],
  [case30746, case30800], [case30952], [], [case31113, case31230], [case31260, case31323],
  [case31446], [case31612], [], [], [],
  [case32003, case32010, case32082], [], [], [], [],
  [], [case32839, case32844, case32853, case32861, case32864, case32866], [case32897, case32926, case32928, case32973, case33007], [], [],
  [], [], [case33550, case33556, case33564, case33575, case33655], [], [case33863, case33864, case33865, case33867, case33871],
  [case33996, case34007], [case34087, case34088, case34089, case34093, case34101, case34102, case34103, case34134, case34138, case34165], [case34198, case34206, case34238], [case34323, case34328, case34334, case34355], [case34441, case34446, case34448, case34449, case34450, case34458, case34489, case34497, case34498, case34500, case34501, case34504, case34505, case34526, case34535],
  [case34639, case34675], [case34703, case34750, case34752, case34767, case34801], [], [case34964, case34971, case34973, case34979, case34981, case35025, case35032, case35034, case35035, case35036, case35038, case35042, case35045, case35047, case35049, case35050, case35051, case35052, case35053, case35054, case35056, case35059], [case35082, case35085, case35101, case35114, case35117, case35120, case35165],
  [case35225, case35242, case35250, case35254, case35255, case35273, case35315], [], [], [case35655], [case35728, case35762],
  [], [], [case36191, case36198, case36223], [case36276, case36279, case36280], [],
  [case36573, case36574, case36596, case36597], [case36609, case36615, case36620, case36621, case36636, case36640, case36646, case36647, case36648, case36652, case36653, case36666, case36668, case36669, case36671, case36694, case36696], [case36748, case36791, case36804, case36852], [], [],
  [], []]

def find? := findFaceCase? groups ntab11
def indices := faceGroupIndices groups ntab11

theorem index_of_find? {i : ℕ} {c : FaceCase 11 Order11.bounds tab11}
    (h : find? i = some c) : c.index = i := index_of_findFaceCase? h

theorem mem_indices_iff {i : ℕ} : i ∈ indices ↔ ∃ c, find? i = some c :=
  mem_faceGroupIndices_iff

theorem coverage_count : indices.length = 367 := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
