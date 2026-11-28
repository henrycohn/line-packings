module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Geometry.Gram.RankThreeMotion
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box00
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box01
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box02
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box03
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box04
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box05
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box06
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box07
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box15

/-! # Ordered-face row 27654

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram

def tree27654 : CoherenceTree 12 := .split (206743370393976) (.split (205265626766245) (.split (204526754952379) (.split (204157319045446) (box27654_0) (box27654_1)) (.split (204896190859312) (box27654_2) (box27654_3))) (.split (206004498580110) (.split (205635062673177) (box27654_4) (box27654_5)) (.split (206373934487043) (box27654_6) (box27654_7)))) (.split (208221114021707) (.split (207482242207841) (.split (207112806300908) (box27654_8) (box27654_9)) (.split (207851678114774) (box27654_10) (box27654_11))) (.split (208959985835573) (.split (208590549928640) (box27654_12) (box27654_13)) (.split (209329421742506) (box27654_14) (box27654_15))))

theorem tree27654_checked : tree27654.withAngles row27654Pattern row27654Orientation.signs row27654Cuts
    (fun _ _ => false) Order12.bounds = true :=
  (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27654_0_checked box27654_1_checked) (CoherenceTree.withAngles_split_of box27654_2_checked box27654_3_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27654_4_checked box27654_5_checked) (CoherenceTree.withAngles_split_of box27654_6_checked box27654_7_checked))) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27654_8_checked box27654_9_checked) (CoherenceTree.withAngles_split_of box27654_10_checked box27654_11_checked)) (CoherenceTree.withAngles_split_of (CoherenceTree.withAngles_split_of box27654_12_checked box27654_13_checked) (CoherenceTree.withAngles_split_of box27654_14_checked box27654_15_checked))))

def case27654 : FaceCase 12 Order12.bounds tab12 where
  index := 27654
  code := ⟨"12 bcd,adef,agh,aijb,bjH,bHk,ckIJ,cEFl,dlG,dGe,fLg,hKi",12,0x850000050002140204028400400404145,[0x8ca28406,0xd0b38806,0x8c03,0x1c613,0x6bab4a16,0xafbc4e16,0x448c24,0x53d024,0x3cd234,0x4b9634,0xe4cd845,0xd921e55,0x936064,0x8b2674,0xa5dea4,0x75aab4,0x8de8c4,0xada0d4]⟩
  orientation := row27654Orientation
  cuts := row27654Cuts
  tree := tree27654
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := tree27654_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
