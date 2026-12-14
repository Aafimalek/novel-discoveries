import Order17Indexed
import Lower
import Order17Link0
import Order17Link1
import Order17Link2
import Order17Link3
import Order17Link4
import Order17Link5
import Order17Link6
import Order17Link7
import Order17Link8
import Order17Link9
import Order17Link10
import Order17Link11
import Order17Link12
import Order17Link13
import Order17Link14
import Order17Link15
import Order17Link16
import Order17Link17
import Order17Link18
import Order17Link19
import Order17Link20
import Order17Link21
import Order17Link22
import Order17Link23
import Order17Link24
import Order17Link25
import Order17Link26
import Order17Link27
import Order17Link28
import Order17Link29
import Order17Link30
import Order17Link31
import Order17Link32
import Order17Link33
import Order17Link34
import Order17Link35
import Order17Link36
import Order17Link37
import Order17Link38
import Order17Link39
import Order17Link40
import Order17Link41
import Order17Link42
import Order17Link43
import Order17Link44
import Order17Link45
import Order17Link46
import Order17Link47
import Order17Link48
import Order17Link49
import Order17Link50
import Order17Link51
import Order17Link52
import Order17Link53
import Order17Link54
import Order17Link55
import Order17Link56
import Order17Link57
import Order17Link58
import Order17Link59
import Order17Link60
import Order17Link61
import Order17Link62
import Order17Link63
import Order17Link64
import Order17Link65
import Order17Link66
import Order17Link67
import Order17Link68
import Order17Link69
import Order17Link70
import Order17Link71
import Order17Link72
import Order17Link73
import Order17Link74
import Order17Link75
import Order17Link76
import Order17Link77
import Order17Link78
import Order17Link79
import Order17Link80
import Order17Link81
import Order17Link82
import Order17Link83
import Order17Link84
import Order17Link85
import Order17Link86
import Order17Link87
import Order17Link88
import Order17Link89
import Order17Link90
import Order17Link91
import Order17Link92
import Order17Link93
import Order17Link94
import Order17Link95
import Order17Link96
import Order17Link97
import Order17Link98
import Order17Link99
import Order17Link100
import Order17Link101
import Order17Link102
import Order17Link103
import Order17Link104
import Order17Link105
import Order17Link106
import Order17Link107
import Order17Link108
import Order17Link109
import Order17Link110
import Order17Link111
import Order17Link112
import Order17Link113
import Order17Link114
import Order17Link115
import Order17Link116
import Order17Link117
import Order17Link118
import Order17Link119
import Order17Link120
import Order17Link121
import Order17Link122
import Order17Link123
import Order17Link124
import Order17Link125
import Order17Link126
import Order17Link127
import Order17Link128
import Order17Link129
import Order17Link130
import Order17Link131
import Order17Link132
import Order17Link133
import Order17Link134
import Order17Link135
import Order17Link136
import Order17Link137
import Order17Link138
import Order17Link139
import Order17Link140
import Order17Link141
import Order17Link142
import Order17Link143
import Order17Link144
import Order17Link145
import Order17Link146
import Order17Link147
import Order17Link148
import Order17Link149
import Order17Link150
import Order17Link151
import Order17Link152
import Order17Link153
import Order17Link154
import Order17Link155
import Order17Link156
import Order17Link157
import Order17Link158
import Order17Link159
import Order17Link160
import Order17Link161
import Order17Link162
import Order17Link163
import Order17Link164
import Order17Link165
import Order17Link166
import Order17Link167
import Order17Link168
import Order17Link169
import Order17Link170
import Order17Link171
import Order17Link172
import Order17Link173
import Order17Link174
import Order17Link175
import Order17Link176
import Order17Link177
import Order17Link178
import Order17Link179
import Order17Link180
import Order17Link181
import Order17Link182
import Order17Link183
import Order17Link184
import Order17Link185
import Order17Link186
import Order17Link187
import Order17Link188
import Order17Link189
import Order17Link190
import Order17Link191
import Order17Link192
import Order17Link193
import Order17Link194
import Order17Link195
import Order17Link196
import Order17Link197
import Order17Link198
import Order17Link199
import Order17Link200
import Order17Link201
import Order17Link202
import Order17Link203
import Order17Link204
import Order17Link205
import Order17Link206
import Order17Link207
import Order17Link208
import Order17Link209
import Order17Link210
import Order17Link211
import Order17Link212
import Order17Link213
import Order17Link214
import Order17Link215
import Order17Link216
import Order17Link217
import Order17Link218
import Order17Link219
import Order17Link220
import Order17Link221
import Order17Link222
import Order17Link223
import Order17Link224
import Order17Link225
import Order17Link226
import Order17Link227
import Order17Link228
import Order17Link229
import Order17Link230
import Order17Link231
import Order17Link232
import Order17Link233
import Order17Link234
import Order17Link235
import Order17Link236
import Order17Link237
import Order17Link238
import Order17Link239
import Order17Link240
import Order17Link241
import Order17Link242
import Order17Link243
import Order17Link244
import Order17Link245
import Order17Link246
import Order17Link247
import Order17Link248
import Order17Link249
import Order17Link250
import Order17Link251
import Order17Link252
import Order17Link253
import Order17Link254
import Order17Link255
import Order17Link256
import Order17Link257
import Order17Link258
import Order17Link259
import Order17Link260
import Order17Link261
import Order17Link262
import Order17Link263
import Order17Link264
import Order17Link265
import Order17Link266
import Order17Link267
import Order17Link268
import Order17Link269
import Order17Link270
import Order17Link271
import Order17Link272
import Order17Link273
import Order17Link274
import Order17Link275
import Order17Link276
import Order17Link277
import Order17Link278
import Order17Link279
import Order17Link280
import Order17Link281
import Order17Link282
import Order17Link283
import Order17Link284
import Order17Link285
import Order17Link286
import Order17Link287
import Order17Link288
import Order17Link289
import Order17Link290
import Order17Link291
import Order17Link292
import Order17Link293
import Order17Link294
import Order17Link295
import Order17Link296
import Order17Link297
import Order17Link298

namespace DegreeFiveOClique
open Census

set_option maxHeartbeats 4000000 in
theorem upper16
    {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Bool)
    (hc : Oclique A) (hd : ∀ v, inD A v + outD A v ≤ 5) :
    Fintype.card V ≤ 16 := by
  have allRows : RefutedRange 0 299 :=
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace0.refuted)
    (Refuted.single Trace1.refuted))
    (RefutedRange.join
    (Refuted.single Trace2.refuted)
    (Refuted.single Trace3.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace4.refuted)
    (Refuted.single Trace5.refuted))
    (RefutedRange.join
    (Refuted.single Trace6.refuted)
    (RefutedRange.join
    (Refuted.single Trace7.refuted)
    (Refuted.single Trace8.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace9.refuted)
    (Refuted.single Trace10.refuted))
    (RefutedRange.join
    (Refuted.single Trace11.refuted)
    (Refuted.single Trace12.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace13.refuted)
    (Refuted.single Trace14.refuted))
    (RefutedRange.join
    (Refuted.single Trace15.refuted)
    (RefutedRange.join
    (Refuted.single Trace16.refuted)
    (Refuted.single Trace17.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace18.refuted)
    (Refuted.single Trace19.refuted))
    (RefutedRange.join
    (Refuted.single Trace20.refuted)
    (Refuted.single Trace21.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace22.refuted)
    (Refuted.single Trace23.refuted))
    (RefutedRange.join
    (Refuted.single Trace24.refuted)
    (RefutedRange.join
    (Refuted.single Trace25.refuted)
    (Refuted.single Trace26.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace27.refuted)
    (Refuted.single Trace28.refuted))
    (RefutedRange.join
    (Refuted.single Trace29.refuted)
    (RefutedRange.join
    (Refuted.single Trace30.refuted)
    (Refuted.single Trace31.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace32.refuted)
    (Refuted.single Trace33.refuted))
    (RefutedRange.join
    (Refuted.single Trace34.refuted)
    (RefutedRange.join
    (Refuted.single Trace35.refuted)
    (Refuted.single Trace36.refuted)))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace37.refuted)
    (Refuted.single Trace38.refuted))
    (RefutedRange.join
    (Refuted.single Trace39.refuted)
    (Refuted.single Trace40.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace41.refuted)
    (Refuted.single Trace42.refuted))
    (RefutedRange.join
    (Refuted.single Trace43.refuted)
    (RefutedRange.join
    (Refuted.single Trace44.refuted)
    (Refuted.single Trace45.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace46.refuted)
    (Refuted.single Trace47.refuted))
    (RefutedRange.join
    (Refuted.single Trace48.refuted)
    (Refuted.single Trace49.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace50.refuted)
    (Refuted.single Trace51.refuted))
    (RefutedRange.join
    (Refuted.single Trace52.refuted)
    (RefutedRange.join
    (Refuted.single Trace53.refuted)
    (Refuted.single Trace54.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace55.refuted)
    (Refuted.single Trace56.refuted))
    (RefutedRange.join
    (Refuted.single Trace57.refuted)
    (Refuted.single Trace58.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace59.refuted)
    (Refuted.single Trace60.refuted))
    (RefutedRange.join
    (Refuted.single Trace61.refuted)
    (RefutedRange.join
    (Refuted.single Trace62.refuted)
    (Refuted.single Trace63.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace64.refuted)
    (Refuted.single Trace65.refuted))
    (RefutedRange.join
    (Refuted.single Trace66.refuted)
    (RefutedRange.join
    (Refuted.single Trace67.refuted)
    (Refuted.single Trace68.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace69.refuted)
    (Refuted.single Trace70.refuted))
    (RefutedRange.join
    (Refuted.single Trace71.refuted)
    (RefutedRange.join
    (Refuted.single Trace72.refuted)
    (Refuted.single Trace73.refuted))))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace74.refuted)
    (Refuted.single Trace75.refuted))
    (RefutedRange.join
    (Refuted.single Trace76.refuted)
    (Refuted.single Trace77.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace78.refuted)
    (Refuted.single Trace79.refuted))
    (RefutedRange.join
    (Refuted.single Trace80.refuted)
    (RefutedRange.join
    (Refuted.single Trace81.refuted)
    (Refuted.single Trace82.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace83.refuted)
    (Refuted.single Trace84.refuted))
    (RefutedRange.join
    (Refuted.single Trace85.refuted)
    (Refuted.single Trace86.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace87.refuted)
    (Refuted.single Trace88.refuted))
    (RefutedRange.join
    (Refuted.single Trace89.refuted)
    (RefutedRange.join
    (Refuted.single Trace90.refuted)
    (Refuted.single Trace91.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace92.refuted)
    (Refuted.single Trace93.refuted))
    (RefutedRange.join
    (Refuted.single Trace94.refuted)
    (Refuted.single Trace95.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace96.refuted)
    (Refuted.single Trace97.refuted))
    (RefutedRange.join
    (Refuted.single Trace98.refuted)
    (RefutedRange.join
    (Refuted.single Trace99.refuted)
    (Refuted.single Trace100.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace101.refuted)
    (Refuted.single Trace102.refuted))
    (RefutedRange.join
    (Refuted.single Trace103.refuted)
    (RefutedRange.join
    (Refuted.single Trace104.refuted)
    (Refuted.single Trace105.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace106.refuted)
    (Refuted.single Trace107.refuted))
    (RefutedRange.join
    (Refuted.single Trace108.refuted)
    (RefutedRange.join
    (Refuted.single Trace109.refuted)
    (Refuted.single Trace110.refuted)))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace111.refuted)
    (Refuted.single Trace112.refuted))
    (RefutedRange.join
    (Refuted.single Trace113.refuted)
    (Refuted.single Trace114.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace115.refuted)
    (Refuted.single Trace116.refuted))
    (RefutedRange.join
    (Refuted.single Trace117.refuted)
    (RefutedRange.join
    (Refuted.single Trace118.refuted)
    (Refuted.single Trace119.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace120.refuted)
    (Refuted.single Trace121.refuted))
    (RefutedRange.join
    (Refuted.single Trace122.refuted)
    (RefutedRange.join
    (Refuted.single Trace123.refuted)
    (Refuted.single Trace124.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace125.refuted)
    (Refuted.single Trace126.refuted))
    (RefutedRange.join
    (Refuted.single Trace127.refuted)
    (RefutedRange.join
    (Refuted.single Trace128.refuted)
    (Refuted.single Trace129.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace130.refuted)
    (Refuted.single Trace131.refuted))
    (RefutedRange.join
    (Refuted.single Trace132.refuted)
    (Refuted.single Trace133.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace134.refuted)
    (Refuted.single Trace135.refuted))
    (RefutedRange.join
    (Refuted.single Trace136.refuted)
    (RefutedRange.join
    (Refuted.single Trace137.refuted)
    (Refuted.single Trace138.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace139.refuted)
    (Refuted.single Trace140.refuted))
    (RefutedRange.join
    (Refuted.single Trace141.refuted)
    (RefutedRange.join
    (Refuted.single Trace142.refuted)
    (Refuted.single Trace143.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace144.refuted)
    (Refuted.single Trace145.refuted))
    (RefutedRange.join
    (Refuted.single Trace146.refuted)
    (RefutedRange.join
    (Refuted.single Trace147.refuted)
    (Refuted.single Trace148.refuted)))))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace149.refuted)
    (Refuted.single Trace150.refuted))
    (RefutedRange.join
    (Refuted.single Trace151.refuted)
    (Refuted.single Trace152.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace153.refuted)
    (Refuted.single Trace154.refuted))
    (RefutedRange.join
    (Refuted.single Trace155.refuted)
    (RefutedRange.join
    (Refuted.single Trace156.refuted)
    (Refuted.single Trace157.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace158.refuted)
    (Refuted.single Trace159.refuted))
    (RefutedRange.join
    (Refuted.single Trace160.refuted)
    (Refuted.single Trace161.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace162.refuted)
    (Refuted.single Trace163.refuted))
    (RefutedRange.join
    (Refuted.single Trace164.refuted)
    (RefutedRange.join
    (Refuted.single Trace165.refuted)
    (Refuted.single Trace166.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace167.refuted)
    (Refuted.single Trace168.refuted))
    (RefutedRange.join
    (Refuted.single Trace169.refuted)
    (Refuted.single Trace170.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace171.refuted)
    (Refuted.single Trace172.refuted))
    (RefutedRange.join
    (Refuted.single Trace173.refuted)
    (RefutedRange.join
    (Refuted.single Trace174.refuted)
    (Refuted.single Trace175.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace176.refuted)
    (Refuted.single Trace177.refuted))
    (RefutedRange.join
    (Refuted.single Trace178.refuted)
    (RefutedRange.join
    (Refuted.single Trace179.refuted)
    (Refuted.single Trace180.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace181.refuted)
    (Refuted.single Trace182.refuted))
    (RefutedRange.join
    (Refuted.single Trace183.refuted)
    (RefutedRange.join
    (Refuted.single Trace184.refuted)
    (Refuted.single Trace185.refuted)))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace186.refuted)
    (Refuted.single Trace187.refuted))
    (RefutedRange.join
    (Refuted.single Trace188.refuted)
    (Refuted.single Trace189.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace190.refuted)
    (Refuted.single Trace191.refuted))
    (RefutedRange.join
    (Refuted.single Trace192.refuted)
    (RefutedRange.join
    (Refuted.single Trace193.refuted)
    (Refuted.single Trace194.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace195.refuted)
    (Refuted.single Trace196.refuted))
    (RefutedRange.join
    (Refuted.single Trace197.refuted)
    (RefutedRange.join
    (Refuted.single Trace198.refuted)
    (Refuted.single Trace199.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace200.refuted)
    (Refuted.single Trace201.refuted))
    (RefutedRange.join
    (Refuted.single Trace202.refuted)
    (RefutedRange.join
    (Refuted.single Trace203.refuted)
    (Refuted.single Trace204.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace205.refuted)
    (Refuted.single Trace206.refuted))
    (RefutedRange.join
    (Refuted.single Trace207.refuted)
    (Refuted.single Trace208.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace209.refuted)
    (Refuted.single Trace210.refuted))
    (RefutedRange.join
    (Refuted.single Trace211.refuted)
    (RefutedRange.join
    (Refuted.single Trace212.refuted)
    (Refuted.single Trace213.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace214.refuted)
    (Refuted.single Trace215.refuted))
    (RefutedRange.join
    (Refuted.single Trace216.refuted)
    (RefutedRange.join
    (Refuted.single Trace217.refuted)
    (Refuted.single Trace218.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace219.refuted)
    (Refuted.single Trace220.refuted))
    (RefutedRange.join
    (Refuted.single Trace221.refuted)
    (RefutedRange.join
    (Refuted.single Trace222.refuted)
    (Refuted.single Trace223.refuted))))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace224.refuted)
    (Refuted.single Trace225.refuted))
    (RefutedRange.join
    (Refuted.single Trace226.refuted)
    (Refuted.single Trace227.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace228.refuted)
    (Refuted.single Trace229.refuted))
    (RefutedRange.join
    (Refuted.single Trace230.refuted)
    (RefutedRange.join
    (Refuted.single Trace231.refuted)
    (Refuted.single Trace232.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace233.refuted)
    (Refuted.single Trace234.refuted))
    (RefutedRange.join
    (Refuted.single Trace235.refuted)
    (Refuted.single Trace236.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace237.refuted)
    (Refuted.single Trace238.refuted))
    (RefutedRange.join
    (Refuted.single Trace239.refuted)
    (RefutedRange.join
    (Refuted.single Trace240.refuted)
    (Refuted.single Trace241.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace242.refuted)
    (Refuted.single Trace243.refuted))
    (RefutedRange.join
    (Refuted.single Trace244.refuted)
    (Refuted.single Trace245.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace246.refuted)
    (Refuted.single Trace247.refuted))
    (RefutedRange.join
    (Refuted.single Trace248.refuted)
    (RefutedRange.join
    (Refuted.single Trace249.refuted)
    (Refuted.single Trace250.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace251.refuted)
    (Refuted.single Trace252.refuted))
    (RefutedRange.join
    (Refuted.single Trace253.refuted)
    (RefutedRange.join
    (Refuted.single Trace254.refuted)
    (Refuted.single Trace255.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace256.refuted)
    (Refuted.single Trace257.refuted))
    (RefutedRange.join
    (Refuted.single Trace258.refuted)
    (RefutedRange.join
    (Refuted.single Trace259.refuted)
    (Refuted.single Trace260.refuted)))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace261.refuted)
    (Refuted.single Trace262.refuted))
    (RefutedRange.join
    (Refuted.single Trace263.refuted)
    (Refuted.single Trace264.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace265.refuted)
    (Refuted.single Trace266.refuted))
    (RefutedRange.join
    (Refuted.single Trace267.refuted)
    (RefutedRange.join
    (Refuted.single Trace268.refuted)
    (Refuted.single Trace269.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace270.refuted)
    (Refuted.single Trace271.refuted))
    (RefutedRange.join
    (Refuted.single Trace272.refuted)
    (RefutedRange.join
    (Refuted.single Trace273.refuted)
    (Refuted.single Trace274.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace275.refuted)
    (Refuted.single Trace276.refuted))
    (RefutedRange.join
    (Refuted.single Trace277.refuted)
    (RefutedRange.join
    (Refuted.single Trace278.refuted)
    (Refuted.single Trace279.refuted))))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace280.refuted)
    (Refuted.single Trace281.refuted))
    (RefutedRange.join
    (Refuted.single Trace282.refuted)
    (Refuted.single Trace283.refuted)))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace284.refuted)
    (Refuted.single Trace285.refuted))
    (RefutedRange.join
    (Refuted.single Trace286.refuted)
    (RefutedRange.join
    (Refuted.single Trace287.refuted)
    (Refuted.single Trace288.refuted)))))
    (RefutedRange.join
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace289.refuted)
    (Refuted.single Trace290.refuted))
    (RefutedRange.join
    (Refuted.single Trace291.refuted)
    (RefutedRange.join
    (Refuted.single Trace292.refuted)
    (Refuted.single Trace293.refuted))))
    (RefutedRange.join
    (RefutedRange.join
    (Refuted.single Trace294.refuted)
    (Refuted.single Trace295.refuted))
    (RefutedRange.join
    (Refuted.single Trace296.refuted)
    (RefutedRange.join
    (Refuted.single Trace297.refuted)
    (Refuted.single Trace298.refuted))))))))))
  exact bound_of_ledger_unsat allRows.ledger_unsat A hc hd

theorem no_order17
    {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Bool)
    (hc : Oclique A) (hd : ∀ v, inD A v + outD A v ≤ 5) :
    Fintype.card V ≠ 17 := by
  have le := upper16 A hc hd
  omega

theorem maximum16 :
    IsGreatest {n : ℕ | ∃ A : Fin n → Fin n → Bool,
      Oclique A ∧ ∀ v, inD A v + outD A v ≤ 5} 16 := by
  refine ⟨⟨A16, known_lower16⟩, ?_⟩
  rintro n ⟨A, hc, hd⟩
  simpa using upper16 A hc hd

#check DegreeFiveOClique.upper16
#check DegreeFiveOClique.no_order17
#check DegreeFiveOClique.maximum16
set_option maxHeartbeats 0 in
#print axioms DegreeFiveOClique.upper16

end DegreeFiveOClique
