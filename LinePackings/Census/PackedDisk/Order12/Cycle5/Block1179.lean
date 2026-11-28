module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1179

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x64c4403aa8342eb70a964c4403aa8342eb724b9b1c02095781914f0a9101ca2566965cf177b764dc02095681914f24264dc02095781914f24b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x7598021a145091253d62020c72853b51067389201cca2851bc90667bb00a4e3309585948114a0398021a14509120407102a881893b398a12511026672095b414c98df00aa8810d79298e9250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x20236651477c9024be90126cb38cbac102c5f622a34bb0099b8c2998922a34bb0099b8c2999722a34bb0099b8c2999b22a34bb0099b8c2998f0126eb184dac10ae9150126eb184dac10ae402)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x43c4604aac24177f7f9a29f2ba0456c0c063a6921b6ac0455b8c01abf921b6ac0455b8c01ac0929f6aa0456c0c0637f01242519d56a21662f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (7, 0x64dc02095681914f0ef64dc02095681914f0eda45802095671912e2e5a45802095671912e2e464dc02095681914f0f1a45802095671912e2e6559f2a20456c0c063c1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x64dc02095681914f20b24556a30099b8c29853545f4b20456c8c06f1b545f4ba0456c8c06f498080e356e464d2b9e5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨unpackHints 5 15 76 [
      (23, 0xa45802095671912e4bea45802095671912e4b7a45802095671912e4b664dc02095681914f244a45802095671912e4b8559f2a20456c0c068b9559f2a20456c0c068e0008d583892ba58a4289b4d80219d45091045d71200a24a06652ef7589b4d80219d45091045d961276ab8095c0c29b237558021a16509124604921b6ac0455b8c02ca6921b6ac0455b8c02ca7921b6ac0455b8c02ca87558021a16509124726929f6aa0456c0c068867558021a165091250397558021a1650912503b00896638ca4d612b43fa29f2ba0456c0c068c2a29f2ba0456c0c06952)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (20, 0x7240c25a6255227d64f64c0e2552685d6370a8b45802095571912e4c87a05455a2023267557564dc02095781914f24a92054559e02322747782398ab0214408d257917558021a1650912472243cc202af02329377ff434c204aee22a9176e37558021a16509125034008c4831524bad577d743cc202a90232d3780643c56552202326757937558021a1650912472343c565522023267579443c56552202326757917558021a1650912503543c5455a2023267565443c5655220232675792)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x886852ee4c96df7d78d80c24d267556364c843c4604aec242abf8067540c24d2255a27d0349b1c02095781914f0a89b00e2552685d63724a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 3 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (16, 0x64dc02095681914f0eca45802095671912e2e3ac0d674d6023123e2e3934d68556023923f0ec2326ab01d4408d050cebbc5454e202312753d7bbc5454e202312753d8bbc5454e202312753d97598021a145091253d90122ca284fbc9066405231369b80bac0c2e4ec01ab0b088f9214ccb1300ae89188bac1cc63eb231369b80bac0c2e4f10126eb184dac10ae91b0126eb184dac10ae405)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x6a046042aa23ad3f6e322596a380b9c0c2e2f424594b280f920464be8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (4, 0xa9a04031c812ad3ca7e65a60219d4509104606732a021a165091253ebb3260219d4509104601)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 3, 0, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x8901455de2449a79b298b2802095671912e406732a021a165091253e4b3260219d45091045ff819c20224c22a974e831181375604626eba44b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 7, 3, 0, 6, 2, 0, 2, 0, 1] 11 2047 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x646602095671914e51f646e02095571912e4c15101595e22435e7a21c646602095671914e520559f2a20456c0c063c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 6, 2, 0, 2, 0, 1] 11 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 2, 0, 1] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 4, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1179
